module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Sharp Third-Moment Characteristic-Function Modulus and Perturbation Bounds

Sharp third-moment characteristic-function bounds for Berry–Esseen estimates (Prawitz 1973;
Ushakov 1999; Shevtsova 2010, 2012, 2014) under standard Lean axioms:

1. **Symmetrized third moment**: $\iint |x - y|^3 \, d\mu(x)\, d\mu(y) \le 2\beta_3 + 2$.
2. **Cosine majorants**: $\cos u \le a + B u^2 + C |u|^3$ ($c_* = 0.09917$, Shevtsova's triples,
   and the tangent cubic at $u_0 \in [4, 2\pi]$).
3. **Characteristic-function modulus bounds**: upper bounds on $\|\varphi_\mu(s)\|^2$.
4. **Rademacher-perturbation bounds**: comparisons of $\varphi_\mu(s)$ to $\cos s$.
5. **Single-step and power difference bounds**: Gaussian comparison and $z^n - w^n$ telescoping.

## Main results

* `integral_prod_abs_sub_cube_le_two_add_two`: sharp symmetrized third-moment bound.
* `cos_le_one_sub_sq_div_two_add_cstar`, `cos_le_triple_one`, `cos_le_triple_two`,
  `cos_le_triple_three`, `cos_le_tangent_cubic`: sharp global and tangent cubic cosine majorants.
* `norm_charFun_sq_le_of_cos_bound`, `norm_charFun_sq_le_cstar`, `norm_charFun_sq_le_cosine`:
  symmetrized characteristic-function modulus upper bounds.
* `abs_mul_cos_sub_sin_le_cube_div_three`, `abs_mul_cos_sub_sin_le_sq_div_two`,
  `abs_sin_sub_sin_mul_le_cube`, `abs_cos_sub_cos_add_le_cube`,
  `integral_abs_mul_abs_sq_sub_one_le`, `abs_im_charFun_le_sqrt`,
  `abs_re_charFun_sub_cos_le`, `norm_charFun_le_rademacher`: Rademacher-perturbation bounds.
* `abs_cos_sub_exp_neg_half_sq_le`, `norm_charFun_sub_exp_le_hypot`,
  `norm_charFun_sub_exp_le_add_pow_five`, `norm_charFun_sub_exp_le_rademacher`,
  `norm_pow_sub_pow_le_am`, `one_sub_le_exp_neg_sub_half_sq`: Gaussian comparison and
  power-difference bounds.

## References

* H. Prawitz, *Noch einige Ungleichungen für charakteristische Funktionen*,
  Skand. Aktuarietidskr. (1973), 63–73.
* N. G. Ushakov, *Selected Topics in Characteristic Functions*, VSP, Utrecht, 1999.
* I. G. Shevtsova, *An improvement of convergence rate estimates in the Lyapunov theorem*,
  Dokl. Math. 82(3) (2010), 862–864.
* V. Yu. Korolev and I. G. Shevtsova, *A new moment-type estimate of the closeness of
  characteristic functions and its application to the Berry–Esseen inequality*,
  Theory Probab. Appl. 56(4) (2012), 682–711.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381.
-/

public section

open MeasureTheory ProbabilityTheory Real
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

/-! ### Section 1: Sharp Symmetrized Third Moment -/

private lemma integrable_mul_abs_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) : Integrable (fun x : ℝ ↦ x * |x|) μ := by
  refine (integrable_sq_of_integrable_abs_cube hint).mono'
    (continuous_id.mul continuous_abs).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs, sq]

private lemma integrable_prod_sub_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod μ) := by
  have hsq := integrable_sq_of_integrable_abs_cube hint
  refine (((hsq.comp_fst μ).add (hsq.comp_snd μ)).const_mul 2).mono'
    ((continuous_fst.sub continuous_snd).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change (p.1 - p.2) ^ 2 ≤ 2 * (p.1 ^ 2 + p.2 ^ 2); nlinarith [sq_nonneg (p.1 + p.2)]

private lemma integrable_prod_abs_sub_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ 3) (μ.prod μ) := by
  refine (((hint.comp_fst μ).add (hint.comp_snd μ)).const_mul 4).mono'
    ((continuous_fst.sub continuous_snd).abs.pow 3).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  change |p.1 - p.2| ^ 3 ≤ 4 * (|p.1| ^ 3 + |p.2| ^ 3)
  have := pow_le_pow_left₀ (abs_nonneg (p.1 - p.2)) (abs_sub p.1 p.2) 3
  nlinarith [show 0 ≤ (|p.1| + |p.2|) * (|p.1| - |p.2|) ^ 2 by positivity]

/-- Sharp symmetrized third absolute moment inequality:
`∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂(μ.prod μ) ≤ 2 * (∫ x, |x| ^ 3 ∂μ) + 2`. -/
theorem integral_prod_abs_sub_cube_le_two_add_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂(μ.prod μ) ≤ 2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 2 := by
  have hid := integrable_id_of_integrable_abs_cube hint
  have habs := integrable_abs_of_integrable_abs_cube hint
  have hsq := integrable_sq_of_integrable_abs_cube hint
  have hmul := integrable_mul_abs_of_integrable_abs_cube hint
  have hpt : ∀ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ≤ (|p.1| ^ 3 + |p.2| ^ 3) +
      (p.1 ^ 2 * |p.2| + |p.1| * p.2 ^ 2) -
      (2 * (p.1 * |p.1| * p.2) + 2 * (p.1 * (p.2 * |p.2|))) := fun p ↦ by
    have hcube : |p.1 - p.2| ^ 3 = (p.1 - p.2) ^ 2 * |p.1 - p.2| := by rw [pow_succ, sq_abs]
    have hmul_le := mul_le_mul_of_nonneg_left (abs_sub p.1 p.2) (sq_nonneg (p.1 - p.2))
    have h1 : p.1 ^ 2 * |p.1| = |p.1| ^ 3 := by rw [← sq_abs p.1]; ring
    have h2 : p.2 ^ 2 * |p.2| = |p.2| ^ 3 := by rw [← sq_abs p.2]; ring
    nlinarith [hcube, hmul_le, h1, h2]
  have iA : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3 + |p.2| ^ 3) (μ.prod μ) :=
    (hint.comp_fst μ).add (hint.comp_snd μ)
  have iB : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * |p.2| + |p.1| * p.2 ^ 2) (μ.prod μ) :=
    (hsq.mul_prod habs).add (habs.mul_prod hsq)
  have iC : Integrable (fun p : ℝ × ℝ ↦
      2 * (p.1 * |p.1| * p.2) + 2 * (p.1 * (p.2 * |p.2|))) (μ.prod μ) :=
    ((hmul.mul_prod hid).const_mul 2).add ((hid.mul_prod hmul).const_mul 2)
  have iAB : Integrable (fun p : ℝ × ℝ ↦
      (|p.1| ^ 3 + |p.2| ^ 3) + (p.1 ^ 2 * |p.2| + |p.1| * p.2 ^ 2)) (μ.prod μ) := iA.add iB
  have hmono := integral_mono (integrable_prod_abs_sub_cube hint) (iAB.sub iC) hpt
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_sub iAB iC, integral_add iA iB, integral_add (hint.comp_fst μ) (hint.comp_snd μ),
    integral_add (hsq.mul_prod habs) (habs.mul_prod hsq),
    integral_add ((hmul.mul_prod hid).const_mul 2) ((hid.mul_prod hmul).const_mul 2),
    integral_const_mul, integral_const_mul,
    show ∫ p : ℝ × ℝ, |p.1| ^ 3 ∂(μ.prod μ) = ∫ x, |x| ^ 3 ∂μ by
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ |x| ^ 3) (fun _ ↦ (1 : ℝ)),
    show ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ.prod μ) = ∫ x, |x| ^ 3 ∂μ by
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ 3),
    show ∫ p : ℝ × ℝ, p.1 ^ 2 * |p.2| ∂(μ.prod μ) = ∫ x, |x| ∂μ by
      rw [integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ |y|), hvar, one_mul],
    show ∫ p : ℝ × ℝ, |p.1| * p.2 ^ 2 ∂(μ.prod μ) = ∫ x, |x| ∂μ by
      rw [integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ |x|) (fun y : ℝ ↦ y ^ 2), hvar, mul_one],
    integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x * |x|) (fun y : ℝ ↦ y),
    integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y * |y|),
    hmean, mul_zero, zero_mul] at hmono
  linarith [integral_abs_le_one_of_integral_sq_eq_one hsq hvar]

/-! ### Section 2: Sharp Cosine Majorants -/

private noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

private noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private lemma cosTaylor_zero_eval (n : ℕ) (hn : 1 ≤ n) : cosTaylor n 0 = 1 := by
  rw [cosTaylor, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow (by omega : 2 * k ≠ 0)]
  · intro h0; exact absurd (Finset.mem_range.mpr hn) h0

private lemma sinTaylor_zero_eval (n : ℕ) : sinTaylor n 0 = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero (2 * k))]

private lemma hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  have hd : ∀ k ∈ Finset.range n,
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
        ((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) x := fun k _ ↦ by
    refine (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
      ((2 * k + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * k)).ne'
    field_simp [hne, hfac]
  convert HasDerivAt.sum hd using 1 <;> [ext t; skip] <;> simp [sinTaylor, cosTaylor]

private lemma hasDerivAt_cosTaylor_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  have hsplit : cosTaylor (n + 1) = fun t : ℝ ↦ 1 + ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
    ext t; simp only [cosTaylor, Finset.sum_range_succ']; simp [add_comm]
  rw [hsplit]
  have hd : ∀ k ∈ Finset.range n,
      HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
        (-((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) x := fun k _ ↦ by
    refine (((hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
      ((2 * (k + 1)).factorial : ℝ)).congr_deriv ?_
    have hfac : ((2 * (k + 1)).factorial : ℝ) = (2 * k + 2 : ℝ) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hfac, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hne : (2 * k + 2 : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (2 * k + 1)).ne'
    field_simp [hne, hfac_ne]; rw [pow_succ]; push_cast; ring
  convert (hasDerivAt_const x (1 : ℝ)).add (HasDerivAt.sum hd) using 1
  · ext t; simp [Finset.sum_apply]
  · simp [sinTaylor, Finset.sum_neg_distrib]

private lemma le_on_Ici_of_deriv {f g f' g' : ℝ → ℝ} (h0 : f 0 ≤ g 0)
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hd : ∀ t : ℝ, 0 ≤ t → f' t ≤ g' t) {x : ℝ} (hx : 0 ≤ x) : f x ≤ g x :=
  sub_nonneg.mp <| (sub_nonneg.mpr h0).trans <| monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ ((hg t).sub (hf t)).continuousAt.continuousWithinAt)
    (fun t _ ↦ ((hg t).sub (hf t)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; rw [((hg t).sub (hf t)).deriv]
      exact sub_nonneg.mpr (hd t (Set.mem_Ioi.mp ht).le))
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private lemma cos_sin_taylor_bounds : ∀ m : ℕ, ∀ x : ℝ, 0 ≤ x →
    Real.cos x ≤ cosTaylor (2 * m + 1) x ∧ Real.sin x ≤ sinTaylor (2 * m + 1) x ∧
    cosTaylor (2 * m + 2) x ≤ Real.cos x ∧ sinTaylor (2 * m + 2) x ≤ Real.sin x := by
  intro m; induction m with
  | zero =>
    intro x hx
    have h1 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosTaylor 1 t := fun t _ ↦ by
      simpa [cosTaylor] using Real.cos_le_one t
    have h2 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinTaylor 1 t := fun t ht ↦
      le_on_Ici_of_deriv (by simp [sinTaylor_zero_eval]) Real.hasDerivAt_sin
        (hasDerivAt_sinTaylor 1) (fun s hs ↦ h1 s hs) ht
    have h3 : ∀ t : ℝ, 0 ≤ t → cosTaylor 2 t ≤ Real.cos t := fun t ht ↦
      le_on_Ici_of_deriv (by simp [cosTaylor_zero_eval]) (hasDerivAt_cosTaylor_succ 1)
        Real.hasDerivAt_cos (fun s hs ↦ by linarith [h2 s hs]) ht
    have h4 : ∀ t : ℝ, 0 ≤ t → sinTaylor 2 t ≤ Real.sin t := fun t ht ↦
      le_on_Ici_of_deriv (by simp [sinTaylor_zero_eval]) (hasDerivAt_sinTaylor 2)
        Real.hasDerivAt_sin (fun s hs ↦ h3 s hs) ht
    exact ⟨h1 x hx, h2 x hx, h3 x hx, h4 x hx⟩
  | succ m ih =>
    have h1 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosTaylor (2 * (m + 1) + 1) t := fun t ht ↦ by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
      exact le_on_Ici_of_deriv (by simp [cosTaylor_zero_eval]) Real.hasDerivAt_cos
        (hasDerivAt_cosTaylor_succ (2 * m + 2)) (fun s hs ↦ by linarith [(ih s hs).2.2.2]) ht
    have h2 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinTaylor (2 * (m + 1) + 1) t := fun t ht ↦
      le_on_Ici_of_deriv (by simp [sinTaylor_zero_eval]) Real.hasDerivAt_sin
        (hasDerivAt_sinTaylor (2 * (m + 1) + 1)) (fun s hs ↦ h1 s hs) ht
    have h3 : ∀ t : ℝ, 0 ≤ t → cosTaylor (2 * (m + 1) + 2) t ≤ Real.cos t := fun t ht ↦
      le_on_Ici_of_deriv (by simp [cosTaylor_zero_eval])
        (hasDerivAt_cosTaylor_succ (2 * (m + 1) + 1))
        Real.hasDerivAt_cos (fun s hs ↦ by linarith [h2 s hs]) ht
    have h4 : ∀ t : ℝ, 0 ≤ t → sinTaylor (2 * (m + 1) + 2) t ≤ Real.sin t := fun t ht ↦
      le_on_Ici_of_deriv (by simp [sinTaylor_zero_eval]) (hasDerivAt_sinTaylor (2 * (m + 1) + 2))
        Real.hasDerivAt_sin (fun s hs ↦ h3 s hs) ht
    intro x hx; exact ⟨h1 x hx, h2 x hx, h3 x hx, h4 x hx⟩

private lemma quad_nonneg_of_disc {A0 A1 A2 h : ℝ} (hA2 : 0 < A2)
    (hdisc : A1 ^ 2 ≤ 4 * A0 * A2) : 0 ≤ A0 + A1 * h + A2 * h ^ 2 := by
  have hmul : 0 ≤ 4 * A2 * (A0 + A1 * h + A2 * h ^ 2) := by
    rw [show 4 * A2 * (A0 + A1 * h + A2 * h ^ 2) =
      (2 * A2 * h + A1) ^ 2 + (4 * A0 * A2 - A1 ^ 2) by ring]
    exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hdisc)
  nlinarith

private lemma cos_le_on_Icc (a B C l rEnd cos_hi sin_lo sin_hi : ℝ)
    (hC : 0 ≤ C) (hlr : l ≤ rEnd) (hr1 : (rEnd - l) / 2 ≤ 1)
    (hcos_hi : Real.cos ((l + rEnd) / 2) ≤ cos_hi)
    (hsin_lo : sin_lo ≤ Real.sin ((l + rEnd) / 2)) (hsin_hi : Real.sin ((l + rEnd) / 2) ≤ sin_hi)
    (hquad :
      let c := (l + rEnd) / 2; let r := (rEnd - l) / 2
      let A0 := a + B * c ^ 2 + C * c ^ 3 - cos_hi - (sin_hi - sin_lo) / 2 * r
      let A1 := 2 * B * c + 3 * C * c ^ 2 + (sin_lo + sin_hi) / 2
      let A2 := B + 3 * C * c + cos_hi / 2 - C * r - r ^ 2 / 24 - r / 6
      0 ≤ A0 - |A1| * r + min 0 A2 * r ^ 2 ∨ (0 < A2 ∧ 0 ≤ A0 ∧ A1 ^ 2 ≤ 4 * A0 * A2))
    {u : ℝ} (hul : l ≤ u) (hur : u ≤ rEnd) : Real.cos u ≤ a + B * u ^ 2 + C * u ^ 3 := by
  let c := (l + rEnd) / 2; let r := (rEnd - l) / 2; let h := u - c
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr_sq : r ^ 2 ≤ 1 := by nlinarith [show r ≤ 1 from hr1]
  have hh_abs : |h| ≤ r := by rw [abs_le]; dsimp only [h, c, r]; constructor <;> linarith
  have hh_sq : h ^ 2 ≤ r ^ 2 := by rw [← sq_abs h]; exact pow_le_pow_left₀ (abs_nonneg h) hh_abs 2
  have hc1 := mul_le_mul_of_nonneg_right hcos_hi (by linarith : 0 ≤ 1 - h ^ 2 / 2)
  have hc2 : Real.cos c * (Real.cos h - (1 - h ^ 2 / 2)) ≤ r ^ 2 / 24 * h ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.cos_le_one c)
      (sub_nonneg.mpr (one_sub_sq_div_two_le_cos h))
    have hδ_le := sub_le_iff_le_add'.mpr (cos_le_one_sub_sq_div_two_add_pow_four_div_24 h)
    have h2 : h ^ 4 / 24 ≤ r ^ 2 / 24 * h ^ 2 := by
      rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring]; nlinarith [sq_nonneg h]
    linarith
  have hs1 : -(Real.sin c * h) ≤ -(sin_lo + sin_hi) / 2 * h + (sin_hi - sin_lo) / 2 * r := by
    have hmid : |Real.sin c - (sin_lo + sin_hi) / 2| ≤ (sin_hi - sin_lo) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hmul := mul_le_mul hmid hh_abs (abs_nonneg h) (by linarith)
    rw [← abs_mul] at hmul; linarith [(abs_le.mp hmul).1]
  have hs2 : -(Real.sin c * (Real.sin h - h)) ≤ r / 6 * h ^ 2 := by
    have h1 := (neg_le_abs (Real.sin c * (Real.sin h - h))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (Real.abs_sin_le_one c) (abs_sin_sub_self_le_abs_cube_div_six h)
      (abs_nonneg _) zero_le_one
    have h3 : |h| ^ 3 / 6 ≤ r / 6 * h ^ 2 := by
      rw [show |h| ^ 3 = |h| * h ^ 2 by rw [← sq_abs h]; ring]; nlinarith [hh_abs, sq_nonneg h]
    linarith
  have hcos_u : Real.cos (c + h) ≤ cos_hi * (1 - h ^ 2 / 2) - (sin_lo + sin_hi) / 2 * h +
      (sin_hi - sin_lo) / 2 * r + (r ^ 2 / 24 + r / 6) * h ^ 2 := by
    rw [Real.cos_add, show Real.cos c * Real.cos h - Real.sin c * Real.sin h =
      Real.cos c * (1 - h ^ 2 / 2) + Real.cos c * (Real.cos h - (1 - h ^ 2 / 2)) -
        Real.sin c * h - Real.sin c * (Real.sin h - h) by ring]
    linarith [hc1, hc2, hs1, hs2]
  have hCh3 : -(C * r * h ^ 2) ≤ C * h ^ 3 := by
    nlinarith [hC, show -(r * h ^ 2) ≤ h ^ 3 by nlinarith [(abs_le.mp hh_abs).1, sq_nonneg h]]
  let A0 := a + B * c ^ 2 + C * c ^ 3 - cos_hi - (sin_hi - sin_lo) / 2 * r
  let A1 := 2 * B * c + 3 * C * c ^ 2 + (sin_lo + sin_hi) / 2
  let A2 := B + 3 * C * c + cos_hi / 2 - C * r - r ^ 2 / 24 - r / 6
  have hpoly_u : A0 + A1 * h + A2 * h ^ 2 ≤ a + B * u ^ 2 + C * u ^ 3 - Real.cos u := by
    have hu : u = c + h := by simp [h]
    rw [hu, show a + B * (c + h) ^ 2 + C * (c + h) ^ 3 = (a + B * c ^ 2 + C * c ^ 3) +
        (2 * B * c + 3 * C * c ^ 2) * h + (B + 3 * C * c) * h ^ 2 + C * h ^ 3 by ring]
    linarith [hcos_u, hCh3, show A0 + A1 * h + A2 * h ^ 2 = (a + B * c ^ 2 + C * c ^ 3) +
      (2 * B * c + 3 * C * c ^ 2) * h + (B + 3 * C * c) * h ^ 2 - C * r * h ^ 2 -
      (cos_hi * (1 - h ^ 2 / 2) - (sin_lo + sin_hi) / 2 * h + (sin_hi - sin_lo) / 2 * r +
        (r ^ 2 / 24 + r / 6) * h ^ 2) by dsimp only [A0, A1, A2]; ring]
  have hquad_r : 0 ≤ A0 + A1 * h + A2 * h ^ 2 := by
    dsimp only at hquad
    change 0 ≤ A0 - |A1| * r + min 0 A2 * r ^ 2 ∨ (0 < A2 ∧ 0 ≤ A0 ∧ A1 ^ 2 ≤ 4 * A0 * A2) at hquad
    rcases hquad with h1 | ⟨hA2, _, hdisc⟩
    · have hA1h : -(|A1| * r) ≤ A1 * h := by
        have := mul_le_mul_of_nonneg_left hh_abs (abs_nonneg A1)
        rw [← abs_mul] at this; exact (abs_le.mp this).1
      have hA2h : min 0 A2 * r ^ 2 ≤ A2 * h ^ 2 := (mul_le_mul_of_nonpos_left hh_sq
        (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg h))
      linarith
    · exact quad_nonneg_of_disc hA2 hdisc
  linarith

private lemma hasDerivAt_cubic_sub_cos (a B C t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + B * u ^ 2 + C * u ^ 3 - Real.cos u)
      (2 * B * t + 3 * C * t ^ 2 + Real.sin t) t :=
  ((((hasDerivAt_const t a).add ((hasDerivAt_pow 2 t).const_mul B)).add
    ((hasDerivAt_pow 3 t).const_mul C)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)

private lemma hasDerivAt_cubic_sub_cos_deriv (B C t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * B * u + 3 * C * u ^ 2 + Real.sin u)
      (2 * B + 6 * C * t + Real.cos t) t :=
  ((((hasDerivAt_id t).const_mul (2 * B)).add ((hasDerivAt_pow 2 t).const_mul (3 * C))).add
    (Real.hasDerivAt_sin t)).congr_deriv (by ring)

private lemma cos_le_on_convex_Icc (a B C L u0 R cos_hi sin_lo sin_hi : ℝ)
    (hC : 0 ≤ C) (hLu0 : L ≤ u0) (hu0R : u0 ≤ R) (hconv : 0 ≤ 2 * B + 6 * C * L - 1)
    (hcos_hi : Real.cos u0 ≤ cos_hi) (hsin_lo : sin_lo ≤ Real.sin u0)
    (hsin_hi : Real.sin u0 ≤ sin_hi)
    (hc1 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo) * (L - u0))
    (hc2 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi) * (L - u0))
    (hc3 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo) * (R - u0))
    (hc4 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi) * (R - u0))
    {u : ℝ} (huL : L ≤ u) (huR : u ≤ R) : Real.cos u ≤ a + B * u ^ 2 + C * u ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ a + B * t ^ 2 + C * t ^ 3 - Real.cos t
  let f' : ℝ → ℝ := fun t ↦ 2 * B * t + 3 * C * t ^ 2 + Real.sin t
  have hf_d : ∀ t : ℝ, HasDerivAt f (f' t) t := hasDerivAt_cubic_sub_cos a B C
  have hf'_d : ∀ t : ℝ, HasDerivAt f' (2 * B + 6 * C * t + Real.cos t) t :=
    hasDerivAt_cubic_sub_cos_deriv B C
  have hf'_mono : MonotoneOn f' (Set.Ici L) := monotoneOn_of_deriv_nonneg (convex_Ici L)
    (fun t _ ↦ (hf'_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hf'_d t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hf'_d t).deriv]
      have := mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp ht).le hC
      linarith [Real.neg_one_le_cos t])
  let g : ℝ → ℝ := fun t ↦ f t - (f u0 + f' u0 * (t - u0))
  have hg_d : ∀ t : ℝ, HasDerivAt g (f' t - f' u0) t := fun t ↦
    (hf_d t).sub (((hasDerivAt_const t (f u0)).add
      (((hasDerivAt_id t).sub_const u0).const_mul (f' u0))).congr_deriv (by ring))
  have htangent : f u0 + f' u0 * (u - u0) ≤ f u := by
    rcases le_total u0 u with hu_ge | hu_le
    · have hg_mono : MonotoneOn g (Set.Ici u0) := monotoneOn_of_deriv_nonneg (convex_Ici u0)
        (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hg_d t).deriv, sub_nonneg]
          exact hf'_mono (Set.mem_Ici.mpr hLu0)
            (Set.mem_Ici.mpr (hLu0.trans (Set.mem_Ioi.mp ht).le)) (Set.mem_Ioi.mp ht).le)
      have hgu : 0 ≤ g u := (by simp [g] : g u0 = 0) ▸
        hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu_ge) hu_ge
      dsimp only [g] at hgu; linarith
    · have hg_anti : AntitoneOn g (Set.Icc L u0) := antitoneOn_of_deriv_nonpos (convex_Icc L u0)
        (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hg_d t).deriv, sub_nonpos]
          exact hf'_mono (Set.mem_Ici.mpr ht.1.le) (Set.mem_Ici.mpr hLu0) ht.2.le)
      have hgu : 0 ≤ g u := (by simp [g] : g u0 = 0) ▸ hg_anti ⟨huL, hu_le⟩ ⟨hLu0, le_rfl⟩ hu_le
      dsimp only [g] at hgu; linarith
  have : a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi ≤ f u0 := by dsimp only [f]; linarith
  have hfp_lo : 2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo ≤ f' u0 := by dsimp only [f']; linarith
  have hfp_hi : f' u0 ≤ 2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi := by dsimp only [f']; linarith
  have hlin_nn : 0 ≤ f u0 + f' u0 * (u - u0) := by
    rcases le_total u0 u with hu_ge | hu_le
    · have hmul := mul_le_mul_of_nonneg_right hfp_lo (sub_nonneg.mpr hu_ge)
      by_cases hneg : 0 ≤ 2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo
      · have : 0 ≤ a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi := by nlinarith [sub_nonpos.mpr hLu0]
        nlinarith [sub_nonneg.mpr hu_ge]
      · push Not at hneg; nlinarith [huR, show (2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo) * (R - u0) ≤
          (2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo) * (u - u0) by nlinarith [huR]]
    · have hmul := mul_le_mul_of_nonpos_right hfp_hi (sub_nonpos.mpr hu_le)
      by_cases hpos : 2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi ≤ 0
      · have : 0 ≤ a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi := by nlinarith [sub_nonneg.mpr hu0R]
        nlinarith [sub_nonpos.mpr hu_le]
      · push Not at hpos; nlinarith [huL, show (2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi) * (L - u0) ≤
          (2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi) * (u - u0) by nlinarith [huL]]
  have hfu : 0 ≤ f u := hlin_nn.trans htangent; dsimp only [f] at hfu; linarith

private lemma cos_le_on_convex_tail (a B C L u0 R cos_hi sin_lo sin_hi : ℝ)
    (hLu0 : L ≤ u0) (hu0R : u0 ≤ R) (hC : 0 ≤ C) (ha : 1 ≤ a)
    (hconv : 0 ≤ 2 * B + 6 * C * L - 1) (htail : 0 ≤ B + C * R)
    (hcos_hi : Real.cos u0 ≤ cos_hi) (hsin_lo : sin_lo ≤ Real.sin u0)
    (hsin_hi : Real.sin u0 ≤ sin_hi)
    (hc1 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo) * (L - u0))
    (hc2 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi) * (L - u0))
    (hc3 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_lo) * (R - u0))
    (hc4 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - cos_hi) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sin_hi) * (R - u0))
    {u : ℝ} (huL : L ≤ u) : Real.cos u ≤ a + B * u ^ 2 + C * u ^ 3 := by
  by_cases huR : R ≤ u
  · have hBC : 0 ≤ B + C * u := by nlinarith
    have hpoly : 1 ≤ a + B * u ^ 2 + C * u ^ 3 := by
      rw [show a + B * u ^ 2 + C * u ^ 3 = a + u ^ 2 * (B + C * u) by ring]
      nlinarith [sq_nonneg u]
    exact (Real.cos_le_one u).trans hpoly
  · exact cos_le_on_convex_Icc a B C L u0 R cos_hi sin_lo sin_hi hC hLu0 hu0R hconv
      hcos_hi hsin_lo hsin_hi hc1 hc2 hc3 hc4 huL (le_of_not_ge huR)

private lemma cos_le_taylor_convex_tail (m : ℕ) (a B C L u0 R ch sl sh : ℝ)
    (hu0 : 0 ≤ u0) (hLu0 : L ≤ u0) (hu0R : u0 ≤ R) (hC : 0 ≤ C := by norm_num)
    (ha : 1 ≤ a := by norm_num) (hconv : 0 ≤ 2 * B + 6 * C * L - 1 := by norm_num)
    (htail : 0 ≤ B + C * R := by norm_num)
    (hcv : cosTaylor (2 * m + 3) u0 ≤ ch := by
      simp only [cosTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (hsl : sl ≤ sinTaylor (2 * m + 2) u0 := by
      simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (hsh : sinTaylor (2 * m + 3) u0 ≤ sh := by
      simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (hc1 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - ch) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sl) * (L - u0) := by norm_num)
    (hc2 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - ch) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sh) * (L - u0) := by norm_num)
    (hc3 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - ch) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sl) * (R - u0) := by norm_num)
    (hc4 : 0 ≤ (a + B * u0 ^ 2 + C * u0 ^ 3 - ch) +
        (2 * B * u0 + 3 * C * u0 ^ 2 + sh) * (R - u0) := by norm_num)
    {u : ℝ} (huL : L ≤ u) : Real.cos u ≤ a + B * u ^ 2 + C * u ^ 3 := by
  have hb := cos_sin_taylor_bounds (m + 1) u0 hu0
  have hsin_lo : sinTaylor (2 * m + 2) u0 ≤ Real.sin u0 := by
    simpa [Nat.mul_add] using (cos_sin_taylor_bounds m u0 hu0).2.2.2
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at hb
  exact cos_le_on_convex_tail a B C L u0 R ch sl sh hLu0 hu0R hC ha hconv htail
    (hb.1.trans hcv) (hsl.trans hsin_lo) (hb.2.1.trans hsh) hc1 hc2 hc3 hc4 huL

private lemma cos_le_mid_pi_of_poly (a B C L R : ℝ)
    (hquad : ∀ u : ℝ, L ≤ u → u ≤ R →
      -1 + (u - 3.1415) ^ 2 / 2 ≤ a + B * u ^ 2 + C * u ^ 3 ∧
      -1 + (u - 3.1416) ^ 2 / 2 ≤ a + B * u ^ 2 + C * u ^ 3)
    {u : ℝ} (huL : L ≤ u) (huR : u ≤ R) : Real.cos u ≤ a + B * u ^ 2 + C * u ^ 3 := by
  have hcos_sub := Real.cos_sub_pi u; have hlb := one_sub_sq_div_two_le_cos (u - Real.pi)
  have hpi1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h12 := hquad u huL huR
  by_cases hp : u ≤ Real.pi
  · have : (u - Real.pi) ^ 2 ≤ (u - 3.1416) ^ 2 := by nlinarith
    linarith [h12.2]
  · have : (u - Real.pi) ^ 2 ≤ (u - 3.1415) ^ 2 := by nlinarith
    linarith [h12.1]

/-- Sharp global cosine majorant with optimal constant `c_* = 9917 / 100000`:
`cos u ≤ 1 - u ^ 2 / 2 + (9917 / 100000) * |u| ^ 3` for all `u : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add_cstar (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + (9917 / 100000 : ℝ) * |u| ^ 3 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq, abs_neg] using this (-u) (by linarith)
  rw [abs_of_nonneg hu]
  by_cases h1 : u ≤ 238 / 100
  · have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_24 u
    have hpow : 0 ≤ u ^ 3 := pow_nonneg hu 3; nlinarith
  · push Not at h1
    by_cases h2 : u ≤ 337 / 100
    · refine (cos_le_mid_pi_of_poly 1 (-1 / 2) (9917 / 100000) (238 / 100) (337 / 100) ?_
        h1.le h2).trans_eq (by ring)
      intro x hx1 _; have hcube : 0 ≤ (x - 238 / 100) ^ 3 := pow_nonneg (by linarith) 3
      constructor <;> nlinarith [hcube, sq_nonneg (x - 238 / 100)]
    · push Not at h2
      exact (cos_le_taylor_convex_tail 4 1 (-1 / 2) (9917 / 100000) (337 / 100) (799 / 200)
        (505 / 100) (-657419 / 1000000) (-753525 / 1000000) (-753524 / 1000000)
        (by norm_num) (by norm_num) (by norm_num) (huL := h2.le)).trans_eq (by ring)

/-- First Shevtsova cosine majorant triple `(1.00827, -0.55, 0.112)`. -/
theorem cos_le_triple_one (u : ℝ) :
    Real.cos u ≤ 100827 / 100000 - (55 / 100 : ℝ) * u ^ 2 + (112 / 1000 : ℝ) * |u| ^ 3 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq, abs_neg] using this (-u) (by linarith)
  rw [abs_of_nonneg hu]
  by_cases h1 : u ≤ 1
  · have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_24 u
    have h4 : u ^ 4 ≤ u ^ 3 := by linarith [mul_nonneg (pow_nonneg hu 3) (sub_nonneg.mpr h1)]
    have hfac : 0 ≤ (u - 10 / 21) ^ 2 * (u + 5 / 21) := by positivity
    nlinarith
  · push Not at h1
    by_cases h2 : u ≤ 21 / 10
    · have hcos := cos_le_one_sub_sq_div_two_add_pow_four_div_24 u
      have hmul : 0 ≤ (u - 1) * (21 / 10 - u) := by nlinarith
      nlinarith [sq_nonneg u]
    · push Not at h2
      by_cases h3 : u ≤ 313 / 100
      · refine (cos_le_mid_pi_of_poly (100827 / 100000) (-55 / 100) (112 / 1000) (21 / 10)
          (313 / 100) ?_ h2.le h3).trans_eq (by ring)
        intro x hx1 _; have hcube : 0 ≤ (x - 21 / 10) ^ 3 := pow_nonneg (by linarith) 3
        constructor <;> nlinarith [hcube, sq_nonneg (x - 21 / 10)]
      · push Not at h3
        exact (cos_le_taylor_convex_tail 5 (100827 / 100000) (-55 / 100) (112 / 1000) (313 / 100)
          (37 / 10) (492 / 100) (-8481 / 10000) (-529837 / 1000000) (-132459 / 250000)
          (by norm_num) (by norm_num) (by norm_num) (huL := h3.le)).trans_eq (by ring)

private noncomputable def cosT7 (x : ℝ) : ℝ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
  x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600

private noncomputable def sinT6 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800

private noncomputable def sinT7 (x : ℝ) : ℝ := sinT6 x + x ^ 13 / 6227020800

private lemma cos_le_taylor3_Icc (a B C l rEnd : ℝ) {u : ℝ} (hul : l ≤ u) (hur : u ≤ rEnd)
    (hC : 0 ≤ C := by norm_num) (hlr : l ≤ rEnd := by norm_num)
    (hr1 : (rEnd - l) / 2 ≤ 1 := by norm_num) (hmid0 : 0 ≤ l + rEnd := by norm_num)
    (hquad :
      let c := (l + rEnd) / 2; let r := (rEnd - l) / 2
      let ch := cosT7 c; let sl := sinT6 c; let sh := sinT7 c
      let A0 := a + B * c ^ 2 + C * c ^ 3 - ch - (sh - sl) / 2 * r
      let A1 := 2 * B * c + 3 * C * c ^ 2 + (sl + sh) / 2
      let A2 := B + 3 * C * c + ch / 2 - C * r - r ^ 2 / 24 - r / 6
      0 ≤ A0 - |A1| * r + min 0 A2 * r ^ 2 ∨ (0 < A2 ∧ 0 ≤ A0 ∧ A1 ^ 2 ≤ 4 * A0 * A2) := by
        norm_num [cosT7, sinT7, sinT6]) :
    Real.cos u ≤ a + B * u ^ 2 + C * u ^ 3 := by
  have hc0 : 0 ≤ (l + rEnd) / 2 := by linarith
  have hb := cos_sin_taylor_bounds 3 ((l + rEnd) / 2) hc0
  have hsin_lo : sinTaylor 6 ((l + rEnd) / 2) ≤ Real.sin ((l + rEnd) / 2) := by
    simpa using (cos_sin_taylor_bounds 2 ((l + rEnd) / 2) hc0).2.2.2
  have hc_eq : cosTaylor 7 ((l + rEnd) / 2) = cosT7 ((l + rEnd) / 2) := by
    simp only [cosTaylor, cosT7, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num; ring
  have hs6_eq : sinTaylor 6 ((l + rEnd) / 2) = sinT6 ((l + rEnd) / 2) := by
    simp only [sinTaylor, sinT6, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num; ring
  have hs7_eq : sinTaylor 7 ((l + rEnd) / 2) = sinT7 ((l + rEnd) / 2) := by
    simp only [sinTaylor, sinT7, sinT6, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial]; norm_num; ring
  exact cos_le_on_Icc a B C l rEnd (cosT7 _) (sinT6 _) (sinT7 _) hC hlr hr1
    (hc_eq ▸ hb.1) (hs6_eq ▸ hsin_lo) (hs7_eq ▸ hb.2.1) hquad hul hur

/-- Second Shevtsova cosine majorant triple `(1.0185, -0.60, 0.126)`. -/
theorem cos_le_triple_two (u : ℝ) :
    Real.cos u ≤ 10185 / 10000 - (60 / 100 : ℝ) * u ^ 2 + (126 / 1000 : ℝ) * |u| ^ 3 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq, abs_neg] using this (-u) (by linarith)
  rw [abs_of_nonneg hu]
  suffices h : Real.cos u ≤
      (10185 / 10000 : ℝ) + (-60 / 100 : ℝ) * u ^ 2 + (126 / 1000 : ℝ) * u ^ 3 by linarith
  exact if h : u ≤ 1 / 2 then cos_le_taylor3_Icc _ _ _ 0 (1 / 2) hu h
  else if h1 : u ≤ 9 / 10 then cos_le_taylor3_Icc _ _ _ (1 / 2) (9 / 10) (le_of_not_ge h) h1
  else if h2 : u ≤ 13 / 10 then cos_le_taylor3_Icc _ _ _ (9 / 10) (13 / 10) (le_of_not_ge h1) h2
  else if h3 : u ≤ 19 / 10 then cos_le_taylor3_Icc _ _ _ (13 / 10) (19 / 10) (le_of_not_ge h2) h3
  else if h4 : u ≤ 27 / 10 then cos_le_taylor3_Icc _ _ _ (19 / 10) (27 / 10) (le_of_not_ge h3) h4
  else if h5 : u ≤ 31 / 10 then cos_le_taylor3_Icc _ _ _ (27 / 10) (31 / 10) (le_of_not_ge h4) h5
  else if h6 : u ≤ 16 / 5 then cos_le_taylor3_Icc _ _ _ (31 / 10) (16 / 5) (le_of_not_ge h5) h6
  else if h7 : u ≤ 83 / 25 then by
    have hb := cos_sin_taylor_bounds 5 (33 / 10) (by norm_num)
    have hsin_lo : sinTaylor 10 (33 / 10) ≤ Real.sin (33 / 10) := by
      simpa using (cos_sin_taylor_bounds 4 (33 / 10) (by norm_num)).2.2.2
    exact cos_le_on_convex_Icc (10185 / 10000) (-60 / 100) (126 / 1000) (16 / 5) (33 / 10) (83 / 25)
      (-987479 / 1000000) (-78873 / 500000) (-31549 / 200000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (hb.1.trans (by simp [cosTaylor, Finset.sum_range_succ, Nat.factorial]; norm_num))
      ((show (-78873 / 500000 : ℝ) ≤ sinTaylor 10 (33 / 10) by
        simp [sinTaylor, Finset.sum_range_succ, Nat.factorial]; norm_num).trans hsin_lo)
      (hb.2.1.trans (by simp [sinTaylor, Finset.sum_range_succ, Nat.factorial]; norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge h6) h7
  else
    cos_le_taylor_convex_tail 4 (10185 / 10000) (-60 / 100) (126 / 1000) (83 / 25) (83 / 25)
      (477 / 100) (-984127 / 1000000) (-177463 / 1000000) (-88731 / 500000)
      (by norm_num) (by norm_num) (by norm_num) (huL := le_of_not_ge h7)

/-- Third Shevtsova cosine majorant triple `(1.0592, -0.65, 0.141)`. -/
theorem cos_le_triple_three (u : ℝ) :
    Real.cos u ≤ 10592 / 10000 - (65 / 100 : ℝ) * u ^ 2 + (141 / 1000 : ℝ) * |u| ^ 3 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq, abs_neg] using this (-u) (by linarith)
  rw [abs_of_nonneg hu]
  suffices h : Real.cos u ≤
      (10592 / 10000 : ℝ) + (-65 / 100 : ℝ) * u ^ 2 + (141 / 1000 : ℝ) * u ^ 3 by linarith
  exact if h : u ≤ 7 / 10 then cos_le_taylor3_Icc _ _ _ 0 (7 / 10) hu h
  else if h1 : u ≤ 11 / 10 then cos_le_taylor3_Icc _ _ _ (7 / 10) (11 / 10) (le_of_not_ge h) h1
  else if h2 : u ≤ 7 / 5 then cos_le_taylor3_Icc _ _ _ (11 / 10) (7 / 5) (le_of_not_ge h1) h2
  else if h3 : u ≤ 17 / 10 then cos_le_taylor3_Icc _ _ _ (7 / 5) (17 / 10) (le_of_not_ge h2) h3
  else if h4 : u ≤ 2 then cos_le_taylor3_Icc _ _ _ (17 / 10) 2 (le_of_not_ge h3) h4
  else if h5 : u ≤ 23 / 10 then cos_le_taylor3_Icc _ _ _ 2 (23 / 10) (le_of_not_ge h4) h5
  else if h6 : u ≤ 5 / 2 then cos_le_taylor3_Icc _ _ _ (23 / 10) (5 / 2) (le_of_not_ge h5) h6
  else if h7 : u ≤ 13 / 5 then cos_le_taylor3_Icc _ _ _ (5 / 2) (13 / 5) (le_of_not_ge h6) h7
  else if h8 : u ≤ 14 / 5 then cos_le_taylor3_Icc _ _ _ (13 / 5) (14 / 5) (le_of_not_ge h7) h8
  else
    cos_le_taylor_convex_tail 3 _ _ _ (14 / 5) (14 / 5) (461 / 100) (-471111 / 500000)
      (83747 / 250000) (334989 / 1000000) (by norm_num) (by norm_num) (by norm_num)
      (huL := le_of_not_ge h8)

private lemma sin_nonpos_of_pi_le_two_pi {t : ℝ} (ht1 : Real.pi ≤ t) (ht2 : t ≤ 2 * Real.pi) :
    Real.sin t ≤ 0 := by
  have := Real.sin_sub_pi t
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t - Real.pi) (by linarith)]

private lemma sin_neg_of_pi_lt_two_pi {t : ℝ} (ht1 : Real.pi < t) (ht2 : t < 2 * Real.pi) :
    Real.sin t < 0 := by
  have := Real.sin_sub_pi t
  linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t - Real.pi) (by linarith)]

private lemma tangent_cubic_coeff_bounds {u₀ : ℝ} (hu0 : u₀ ∈ Set.Icc (4 : ℝ) (2 * Real.pi)) :
    let B := (3 * (Real.cos u₀ - 1) + u₀ * Real.sin u₀) / u₀ ^ 2
    let C := (2 * (1 - Real.cos u₀) - u₀ * Real.sin u₀) / u₀ ^ 3
    0 ≤ C ∧ (u₀ < 2 * Real.pi → 0 < C) ∧ 0 < 2 * B + 1 ∧
      0 ≤ B + 2 * Real.pi * C ∧ 0 < 2 * B + 6 * C * u₀ + Real.cos u₀ := by
  intro B C
  have hu4 : 4 ≤ u₀ := hu0.1; have hu2pi : u₀ ≤ 2 * Real.pi := hu0.2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2; have hu_pos : 0 < u₀ := by linarith
  have hsin_le := sin_nonpos_of_pi_le_two_pi (by linarith) hu2pi
  have hC_nn : 0 ≤ C := div_nonneg (by
    linarith [Real.cos_le_one u₀, mul_nonpos_of_nonneg_of_nonpos hu_pos.le hsin_le]) (by positivity)
  have hC_pos : u₀ < 2 * Real.pi → 0 < C := fun hlt ↦ div_pos (by
    linarith [Real.cos_le_one u₀,
      mul_neg_of_pos_of_neg hu_pos (sin_neg_of_pi_lt_two_pi (by linarith) hlt)]) (by positivity)
  have h2B1 : 0 < 2 * B + 1 := by
    let h : ℝ → ℝ := fun t ↦ 6 * (Real.cos t - 1) + 2 * t * Real.sin t + t ^ 2
    have hh_d : ∀ t : ℝ, HasDerivAt h (2 * t * (1 + Real.cos t) - 4 * Real.sin t) t := fun t ↦
      (((((Real.hasDerivAt_cos t).sub_const 1).const_mul 6).add
        (((hasDerivAt_id t).const_mul 2).mul (Real.hasDerivAt_sin t))).add
          (hasDerivAt_pow 2 t)).congr_deriv (by dsimp [id]; norm_num; ring)
    have hh_mono : MonotoneOn h (Set.Icc 4 (2 * Real.pi)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 4 (2 * Real.pi))
        (fun t _ ↦ (hh_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hh_d t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hh_d t).deriv]
          have hst := sin_nonpos_of_pi_le_two_pi (by linarith [ht.1]) ht.2.le
          nlinarith [ht.1, Real.neg_one_le_cos t])
    have hh4 : 0 < h 4 := by
      have hb := cos_sin_taylor_bounds 3 4 (by norm_num)
      have hc_val : (-654 / 1000 : ℝ) ≤ cosTaylor 8 4 := by
        simp only [cosTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
      have hs_val : (-757 / 1000 : ℝ) ≤ sinTaylor 8 4 := by
        simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
      dsimp only [h]; linarith [hb.2.2.1, hb.2.2.2]
    rw [show 2 * B + 1 = h u₀ / u₀ ^ 2 by dsimp only [B, h]; field_simp [hu_pos.ne']; ring]
    exact div_pos (hh4.trans_le (hh_mono ⟨le_rfl, by linarith⟩ hu0 hu4)) (sq_pos_of_pos hu_pos)
  have htail : 0 ≤ B + 2 * Real.pi * C := by
    rw [show B + 2 * Real.pi * C = ((4 * Real.pi - 3 * u₀) * (1 - Real.cos u₀) -
      (2 * Real.pi - u₀) * u₀ * Real.sin u₀) / u₀ ^ 3 by
        dsimp only [B, C]; field_simp [hu_pos.ne']; ring]
    refine div_nonneg ?_ (pow_nonneg hu_pos.le 3)
    by_cases h43 : u₀ ≤ 4 * Real.pi / 3
    · have h1 := mul_nonneg (by linarith : 0 ≤
      4 * Real.pi - 3 * u₀) (sub_nonneg.mpr (Real.cos_le_one u₀))
      have h2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * Real.pi - u₀) hu_pos.le)
        (neg_nonneg.mpr hsin_le)
      linarith
    · push Not at h43; set t : ℝ := 2 * Real.pi - u₀
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have hcos_t : 1 - Real.cos u₀ ≤ t ^ 2 / 2 := by
        rw [show u₀ = 2 * Real.pi - t by dsimp [t]; ring, Real.cos_two_pi_sub]
        linarith [one_sub_sq_div_two_le_cos t]
      have hsin_t : t - t ^ 3 / 6 ≤ -Real.sin u₀ := by
        rw [show u₀ = 2 * Real.pi - t by dsimp [t]; ring, Real.sin_two_pi_sub, neg_neg]
        have hsin3 := (cos_sin_taylor_bounds 0 t ht0).2.2.2
        simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsin3
        linarith
      have hterm1 := mul_le_mul_of_nonpos_left hcos_t (by linarith : 4 * Real.pi - 3 * u₀ ≤ 0)
      have hterm2 := mul_le_mul_of_nonneg_left hsin_t
        (mul_nonneg ht0 (by linarith : 0 ≤ 2 * Real.pi - t))
      have hpoly_t : 2 * Real.pi * t ^ 2 - t ^ 3 ≤ 16 * Real.pi ^ 3 / 27 := by
        have hfac :
            0 ≤ (2 * Real.pi / 3 - t) * (8 * Real.pi ^ 2 / 9 + 4 * Real.pi * t / 3 - t ^ 2) :=
          mul_nonneg (by dsimp [t]; linarith) (by
            have := mul_nonneg ht0 (by dsimp [t]; linarith : 0 ≤ 4 * Real.pi / 3 - t)
            nlinarith [sq_nonneg Real.pi])
        linarith
      have hpi_cube : 16 * Real.pi ^ 3 / 27 ≤ 6 * Real.pi := by
        have : 16 * Real.pi ^ 2 ≤ 162 := by nlinarith [hpi_lt]
        linarith [mul_nonneg (by linarith : 0 ≤ 162 - 16 * Real.pi ^ 2) Real.pi_pos.le]
      have hquad_t : 0 ≤ t ^ 2 / 6 * (3 * t + (6 * Real.pi - (2 * Real.pi * t ^ 2 - t ^ 3))) :=
        mul_nonneg (by positivity) (by linarith)
      linarith [show (4 * Real.pi - 3 * u₀) * (t ^ 2 / 2) + t * (2 * Real.pi - t) *
        (t - t ^ 3 / 6) = t ^ 2 / 6 * (3 * t + (6 * Real.pi - (2 * Real.pi * t ^ 2 - t ^ 3))) by
          dsimp [t]; ring, show t * (2 * Real.pi - t) * (-Real.sin u₀) =
          -(2 * Real.pi - u₀) * u₀ * Real.sin u₀ by dsimp [t]; ring]
  have hfpp_u0 : 0 < 2 * B + 6 * C * u₀ + Real.cos u₀ := by
    let g : ℝ → ℝ := fun t ↦ 6 * (1 - Real.cos t) - 4 * t * Real.sin t + t ^ 2 * Real.cos t
    rw [show 2 * B + 6 * C * u₀ + Real.cos u₀ = g u₀ / u₀ ^ 2 by
      dsimp [B, C, g]; field_simp [hu_pos.ne']; ring]
    refine div_pos ?_ (sq_pos_of_pos hu_pos)
    by_cases h32 : u₀ ≤ 3 * Real.pi / 2
    · let g' : ℝ → ℝ := fun t ↦ (2 - t ^ 2) * Real.sin t - 2 * t * Real.cos t
      have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
        (((((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 6).sub
          (((hasDerivAt_id t).const_mul 4).mul (Real.hasDerivAt_sin t))).add
          ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_cos t))).congr_deriv
          (by dsimp [g', id]; norm_num; ring)
      have hg_mono : MonotoneOn g (Set.Icc 4 (3 * Real.pi / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 4 (3 * Real.pi / 2))
          (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [interior_Icc] at ht; rw [(hg_d t).deriv]
            have hst : Real.sin t ≤ 0 :=
              sin_nonpos_of_pi_le_two_pi (by linarith [ht.1]) (by linarith [ht.2])
            have hct : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
              (by linarith [ht.1]) (by linarith [ht.2] : t ≤ Real.pi + Real.pi / 2)
            dsimp only [g']
            exact sub_nonneg.mpr (by
              nlinarith [mul_nonneg_of_nonpos_of_nonpos (by nlinarith [ht.1] : 2 - t ^ 2 ≤ 0) hst,
                mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1] : -2 * t ≤ 0) hct]))
      have hg4 : 0 < g 4 := by
        have hb := cos_sin_taylor_bounds 3 4 (by norm_num)
        have hc_val : (-654 / 1000 : ℝ) ≤ cosTaylor 8 4 := by
          simp only [cosTaylor, Finset.sum_range_succ, Finset.sum_range_zero,
            Nat.factorial]; norm_num
        have hs_val : sinTaylor 7 4 ≤ (-756 / 1000 : ℝ) := by
          simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero,
            Nat.factorial]; norm_num
        dsimp only [g]; linarith [hb.2.2.1, hb.2.1]
      exact hg4.trans_le (hg_mono ⟨le_rfl, by linarith⟩ ⟨hu4, h32⟩ hu4)
    · push Not at h32
      have hct : 0 ≤ Real.cos u₀ := by
        linarith [Real.cos_nonneg_of_mem_Icc
          (⟨by linarith, by linarith⟩ : 2 * Real.pi - u₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)),
          Real.cos_two_pi_sub u₀]
      have h1 := mul_nonneg (by nlinarith : 0 ≤ u₀ ^ 2 - 6) hct
      have h2 := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4 * u₀) hsin_le)
      dsimp only [g]; linarith
  exact ⟨hC_nn, hC_pos, h2B1, htail, hfpp_u0⟩

private lemma exists_pos_deriv_right {f f' f'' : ℝ → ℝ} {a : ℝ}
    (hfa : f a = 0) (hf'a : f' a = 0) (hf''a : 0 < f'' a)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    {b : ℝ} (hab : a < b) : ∃ x ∈ Set.Ioo a b, 0 < f x := by
  have hdiff : HasDerivWithinAt f' (f'' a) (Set.Ioi a) a := (hf' a).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hdiff
  have hev : ∀ᶠ x in nhdsWithin a (Set.Ioi a), 0 < f' x := by
    filter_upwards [hdiff.eventually (Ioi_mem_nhds hf''a), self_mem_nhdsWithin] with x hx hxa
    rw [slope_def_field] at hx; linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hxa)).mp hx]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hε_prop⟩ := hev; set x := a + min ((b - a) / 2) (ε / 2)
  have hax : a < x := by dsimp [x]; linarith [lt_min (by linarith : 0 < (b - a) / 2) (half_pos hε)]
  have hxb : x < b := by dsimp [x]; linarith [min_le_left ((b - a) / 2) (ε / 2)]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hax
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ hf t)
  have hca : dist c a < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    linarith [hc.2, show x - a ≤ ε / 2 by dsimp [x]; linarith [min_le_right ((b - a) / 2) (ε / 2)]]
  rw [eq_div_iff (sub_ne_zero.mpr hax.ne')] at hslope
  exact ⟨x, ⟨hax, hxb⟩, by linarith [mul_pos (hε_prop hca hc.1) (sub_pos.mpr hax)]⟩

private lemma exists_pos_deriv_left {f f' f'' : ℝ → ℝ} {b : ℝ}
    (hfb : f b = 0) (hf'b : f' b = 0) (hf''b : 0 < f'' b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    {a : ℝ} (hab : a < b) : ∃ x ∈ Set.Ioo a b, 0 < f x := by
  let g : ℝ → ℝ := fun t ↦ f (-t); let g' : ℝ → ℝ := fun t ↦ -f' (-t)
  have hg : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((hf (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by dsimp only [g']; ring)
  have hg' : ∀ t, HasDerivAt g' (f'' (-t)) t := fun t ↦
    (((hf' (-t)).comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
  obtain ⟨y, hy, hgy⟩ := exists_pos_deriv_right (a := -b) (b := -a)
    (by simp [g, hfb]) (by simp [g', hf'b]) (by simpa using hf''b) hg hg' (by linarith)
  exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simpa [g] using hgy⟩

private lemma rolle {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (ha : g a = 0) (hb : g b = 0)
    (hd : ∀ t, HasDerivAt g (g' t) t) : ∃ c ∈ Set.Ioo a b, g' c = 0 :=
  exists_hasDerivAt_eq_zero hab (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (ha.trans hb.symm) (fun t _ ↦ hd t)

/-- Tangent cubic cosine majorant at `u₀ ∈ [4, 2π]`: for every `u ≥ 0`,
`cos u ≤ 1 + ((3 * (cos u₀ - 1) + u₀ * sin u₀) / u₀ ^ 2) * u ^ 2 +`
`((2 * (1 - cos u₀) - u₀ * sin u₀) / u₀ ^ 3) * u ^ 3`. -/
theorem cos_le_tangent_cubic {u₀ : ℝ} (hu0 : u₀ ∈ Set.Icc (4 : ℝ) (2 * Real.pi))
    {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u ≤
      1 + ((3 * (Real.cos u₀ - 1) + u₀ * Real.sin u₀) / u₀ ^ 2) * u ^ 2 +
        ((2 * (1 - Real.cos u₀) - u₀ * Real.sin u₀) / u₀ ^ 3) * u ^ 3 := by
  set B := (3 * (Real.cos u₀ - 1) + u₀ * Real.sin u₀) / u₀ ^ 2
  set C := (2 * (1 - Real.cos u₀) - u₀ * Real.sin u₀) / u₀ ^ 3
  obtain ⟨_, hC_pos, h2B1, htail, hfpp_u0⟩ := tangent_cubic_coeff_bounds hu0
  have hu_pos : 0 < u₀ := by linarith [hu0.1]
  rcases eq_or_lt_of_le hu0.2 with rfl | hu0_lt
  · rw [show B = 0 by simp [B], show C = 0 by simp [C]]; simpa using Real.cos_le_one u
  · have hC : 0 < C := hC_pos hu0_lt
    by_cases h2pi : 2 * Real.pi ≤ u
    · have hBC : 0 ≤ B + C * u := by nlinarith
      rw [show 1 + B * u ^ 2 + C * u ^ 3 = 1 + u ^ 2 * (B + C * u) by ring]
      exact (Real.cos_le_one u).trans (by nlinarith [sq_nonneg u])
    · push Not at h2pi
      rcases eq_or_lt_of_le hu with rfl | hu_pos_u
      · simp
      · let f : ℝ → ℝ := fun t ↦ 1 + B * t ^ 2 + C * t ^ 3 - Real.cos t
        let f' : ℝ → ℝ := fun t ↦ 2 * B * t + 3 * C * t ^ 2 + Real.sin t
        let f'' : ℝ → ℝ := fun t ↦ 2 * B + 6 * C * t + Real.cos t
        let f''' : ℝ → ℝ := fun t ↦ 6 * C - Real.sin t
        have hf_d : ∀ t : ℝ, HasDerivAt f (f' t) t := hasDerivAt_cubic_sub_cos 1 B C
        have hf'_d : ∀ t : ℝ, HasDerivAt f' (f'' t) t := hasDerivAt_cubic_sub_cos_deriv B C
        have hf''_d : ∀ t : ℝ, HasDerivAt f'' (f''' t) t := fun t ↦
          ((hasDerivAt_const t (2 * B)).add ((hasDerivAt_id t).const_mul (6 * C))).add
            (Real.hasDerivAt_cos t) |>.congr_deriv (by dsimp [f''']; ring)
        have hf0 : f 0 = 0 := by simp [f]
        have hf'0 : f' 0 = 0 := by simp [f']
        have hf''0 : 0 < f'' 0 := by simpa [f''] using h2B1
        have hfu0 : f u₀ = 0 := by dsimp only [f, B, C]; field_simp [hu_pos.ne']; ring
        have hf'u0 : f' u₀ = 0 := by dsimp only [f', B, C]; field_simp [hu_pos.ne']; ring
        have hf'''_pos_pi : ∀ t ∈ Set.Icc Real.pi (2 * Real.pi), 0 < f''' t := fun t ht ↦ by
          dsimp only [f''']; linarith [sin_nonpos_of_pi_le_two_pi ht.1 ht.2]
        have hf''_mono_pi : MonotoneOn f'' (Set.Icc Real.pi (2 * Real.pi)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc Real.pi (2 * Real.pi))
            (fun t _ ↦ (hf''_d t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hf''_d t).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by
              rw [interior_Icc] at ht; rw [(hf''_d t).deriv]
              exact (hf'''_pos_pi t ⟨ht.1.le, ht.2.le⟩).le)
        by_contra hlt; push Not at hlt
        have hfu_neg : f u < 0 := by dsimp only [f]; linarith
        rcases lt_trichotomy u u₀ with hu_lt | rfl | hu_gt
        · obtain ⟨a, ha, hfa_pos⟩ := exists_pos_deriv_right hf0 hf'0 hf''0 hf_d hf'_d hu_pos_u
          obtain ⟨b, hb, hfb_pos⟩ := exists_pos_deriv_left hfu0 hf'u0 hfpp_u0 hf_d hf'_d hu_lt
          obtain ⟨z₁, hz₁, hfz₁⟩ := intermediate_value_Ioo' ha.2.le
            (fun t _ ↦ (hf_d t).continuousAt.continuousWithinAt) ⟨hfu_neg, hfa_pos⟩
          obtain ⟨z₂, hz₂, hfz₂⟩ := intermediate_value_Ioo hb.1.le
            (fun t _ ↦ (hf_d t).continuousAt.continuousWithinAt) ⟨hfu_neg, hfb_pos⟩
          obtain ⟨p₁, hp₁, hfp₁⟩ := rolle (ha.1.trans hz₁.1) hf0 hfz₁ hf_d
          obtain ⟨p₂, hp₂, hfp₂⟩ := rolle (hz₁.2.trans hz₂.1) hfz₁ hfz₂ hf_d
          obtain ⟨p₃, hp₃, hfp₃⟩ := rolle (hz₂.2.trans hb.2) hfz₂ hfu0 hf_d
          obtain ⟨q₁, hq₁, hfq₁⟩ := rolle hp₁.1 hf'0 hfp₁ hf'_d
          obtain ⟨q₂, hq₂, hfq₂⟩ := rolle (hp₁.2.trans hp₂.1) hfp₁ hfp₂ hf'_d
          obtain ⟨q₃, hq₃, hfq₃⟩ := rolle (hp₂.2.trans hp₃.1) hfp₂ hfp₃ hf'_d
          obtain ⟨q₄, hq₄, hfq₄⟩ := rolle hp₃.2 hfp₃ hf'u0 hf'_d
          obtain ⟨r₁, hr₁, hfr₁⟩ := rolle (hq₁.2.trans hq₂.1) hfq₁ hfq₂ hf''_d
          obtain ⟨r₂, hr₂, hfr₂⟩ := rolle (hq₂.2.trans hq₃.1) hfq₂ hfq₃ hf''_d
          obtain ⟨r₃, hr₃, hfr₃⟩ := rolle (hq₃.2.trans hq₄.1) hfq₃ hfq₄ hf''_d
          have hr1_pos : 0 < r₁ := hq₁.1.trans hr₁.1; have hr12 : r₁ < r₂ := hr₁.2.trans hr₂.1
          have hr23 : r₂ < r₃ := hr₂.2.trans hr₃.1
          have hr3_lt : r₃ < 2 * Real.pi := (hr₃.2.trans hq₄.2).trans_le hu0.2
          have hr_lt_pi : ∀ r, 0 < r → r < 2 * Real.pi → f''' r = 0 → r < Real.pi :=
            fun r _ hr2 _ ↦ by
              by_contra hge; push Not at hge; linarith [hf'''_pos_pi r ⟨hge, hr2.le⟩]
          have hr3_pi := hr_lt_pi r₃ (hr1_pos.trans (hr12.trans hr23)) hr3_lt hfr₃
          by_cases hr2_half : r₂ ≤ Real.pi / 2
          · have hsin12 := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
              ⟨by linarith, hr2_half⟩ hr12
            dsimp only [f'''] at hfr₁ hfr₂; linarith
          · push Not at hr2_half
            have hsin23 : Real.sin r₃ < Real.sin r₂ := by
              rw [← Real.sin_pi_sub r₃, ← Real.sin_pi_sub r₂]
              exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
                (by linarith)
            dsimp only [f'''] at hfr₂ hfr₃; linarith
        · linarith [hfu0, hfu_neg]
        · obtain ⟨b, hb, hfb_pos⟩ := exists_pos_deriv_right hfu0 hf'u0 hfpp_u0 hf_d hf'_d hu_gt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hb.2
            (fun t _ ↦ (hf_d t).continuousAt.continuousWithinAt) (fun t _ ↦ hf_d t)
          have hfc_neg : f' c < 0 := by
            rw [eq_div_iff (sub_ne_zero.mpr hb.2.ne')] at hslope; nlinarith [sub_pos.mpr hb.2]
          obtain ⟨d, hd, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' (hb.1.trans hc.1)
            (fun t _ ↦ (hf'_d t).continuousAt.continuousWithinAt) (fun t _ ↦ hf'_d t)
          have hfd_neg : f'' d < 0 := by
            rw [eq_div_iff (sub_ne_zero.mpr (hb.1.trans hc.1).ne')] at hslope'
            nlinarith [sub_pos.mpr (hb.1.trans hc.1)]
          have hpi_u0 : Real.pi ≤ u₀ := by linarith [hu0.1, Real.pi_lt_d2]
          have hmono := hf''_mono_pi ⟨hpi_u0, hu0.2⟩
            ⟨hpi_u0.trans hd.1.le, (hd.2.trans hc.2).trans h2pi |>.le⟩ hd.1.le
          linarith

/-! ### Section 3: Sharp Characteristic-Function Modulus Bounds -/

/-- General symmetrization modulus bound from a global cubic cosine majorant
`cos u ≤ a + B * u ^ 2 + C * |u| ^ 3` with `0 ≤ C`. -/
theorem norm_charFun_sq_le_of_cos_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {a B C : ℝ} (hC : 0 ≤ C) (hcos : ∀ u : ℝ, Real.cos u ≤ a + B * u ^ 2 + C * |u| ^ 3)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖charFun μ s‖ ^ 2 ≤ a + 2 * B * s ^ 2 + 2 * C * ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) * s ^ 3 := by
  rw [norm_charFun_sq_eq_integral_prod_cos μ s]
  have hcos_int : Integrable (fun p : ℝ × ℝ ↦ Real.cos (s * (p.1 - p.2))) (μ.prod μ) :=
    Integrable.of_bound (Real.continuous_cos.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hdom1 : Integrable (fun p : ℝ × ℝ ↦ a + (B * s ^ 2) * (p.1 - p.2) ^ 2) (μ.prod μ) :=
    (integrable_const a).add ((integrable_prod_sub_sq hint).const_mul (B * s ^ 2))
  have hdom := hdom1.add ((integrable_prod_abs_sub_cube hint).const_mul (C * s ^ 3))
  have hmono := integral_mono hcos_int hdom fun p ↦ by
    have h := hcos (s * (p.1 - p.2))
    rw [abs_mul, abs_of_nonneg hs, mul_pow, mul_pow] at h
    dsimp only [Pi.add_apply]; exact h.trans_eq (by ring)
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hdom1 ((integrable_prod_abs_sub_cube hint).const_mul (C * s ^ 3)),
    integral_add (integrable_const a (μ := μ.prod μ))
      ((integrable_prod_sub_sq hint).const_mul (B * s ^ 2)),
    integral_const, integral_const_mul, integral_const_mul,
    integral_prod_sub_sq_eq_two hint hmean hvar] at hmono
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul] at hmono
  have hmul_cube := mul_le_mul_of_nonneg_left
    (integral_prod_abs_sub_cube_le_two_add_two hint hmean hvar) (by positivity : 0 ≤ C * s ^ 3)
  linarith

/-- Sharp cubic symmetrized modulus bound with `c_* = 9917 / 100000`. -/
theorem norm_charFun_sq_le_cstar {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖charFun μ s‖ ^ 2 ≤
      1 - s ^ 2 + 2 * (9917 / 100000 : ℝ) * ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) * s ^ 3 := by
  linarith [norm_charFun_sq_le_of_cos_bound hint hmean hvar (a := 1) (B := -1 / 2)
    (C := 9917 / 100000) (by norm_num)
    (fun u ↦ by linarith [cos_le_one_sub_sq_div_two_add_cstar u]) hs]

/-- Sharp cosine-envelope modulus bound on `((∫ |x| ^ 3 ∂μ) + 1) * s ∈ [4, 2π]`. -/
theorem norm_charFun_sq_le_cosine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) {s : ℝ} (hs : 0 ≤ s)
    (hu : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) * s ∈ Set.Icc (4 : ℝ) (2 * Real.pi)) :
    ‖charFun μ s‖ ^ 2 ≤ 1 - 2 * (1 - Real.cos (((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) * s)) /
        ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) ^ 2 := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ; set u₀ := (β3 + 1) * s
  set B := (3 * (Real.cos u₀ - 1) + u₀ * Real.sin u₀) / u₀ ^ 2
  set C := (2 * (1 - Real.cos u₀) - u₀ * Real.sin u₀) / u₀ ^ 3
  have hcos : ∀ u : ℝ, Real.cos u ≤ 1 + B * u ^ 2 + C * |u| ^ 3 := fun u ↦ by
    have h := cos_le_tangent_cubic hu (abs_nonneg u); rwa [Real.cos_abs, sq_abs] at h
  have hbound :=
    norm_charFun_sq_le_of_cos_bound hint hmean hvar (tangent_cubic_coeff_bounds hu).1 hcos hs
  have hβ1_ne : β3 + 1 ≠ 0 := by linarith [one_le_integral_abs_cube hint hvar]
  have hu0_ne : u₀ ≠ 0 := by linarith [hu.1]
  have hid : 1 + 2 * B * s ^ 2 + 2 * C * (β3 + 1) * s ^ 3 =
      1 - 2 * (1 - Real.cos u₀) / (β3 + 1) ^ 2 := by
    rw [show s = u₀ / (β3 + 1) by dsimp only [u₀]; field_simp [hβ1_ne]]
    dsimp only [B, C]; field_simp [hu0_ne, hβ1_ne]; ring
  linarith

/-! ### Section 4: Rademacher-Perturbation Bounds -/

private lemma integrable_cos_mul {μ : Measure ℝ} [IsFiniteMeasure μ] (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.cos (s * x)) μ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Filter.Eventually.of_forall fun _ ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)

private lemma integrable_sin_mul {μ : Measure ℝ} [IsFiniteMeasure μ] (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.sin (s * x)) μ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Filter.Eventually.of_forall fun _ ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)

private lemma hasDerivAt_mul_cos_sub_sin (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u * Real.cos u - Real.sin u) (-(t * Real.sin t)) t :=
  (((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).congr_deriv
    (by simp)

/-- Third-order trigonometric remainder: `|v * cos v - sin v| ≤ v ^ 3 / 3` for `v ≥ 0`. -/
theorem abs_mul_cos_sub_sin_le_cube_div_three {v : ℝ} (hv : 0 ≤ v) :
    |v * Real.cos v - Real.sin v| ≤ v ^ 3 / 3 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun u ↦ u ^ 3 / 3) (t ^ 2) t := fun t ↦
    ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
  rw [abs_le]; constructor
  · exact le_on_Ici_of_deriv (by norm_num) (fun t ↦ (h1 t).neg) hasDerivAt_mul_cos_sub_sin
      (fun t ht ↦ by nlinarith [Real.sin_le ht]) hv
  · exact le_on_Ici_of_deriv (by norm_num) hasDerivAt_mul_cos_sub_sin h1 (fun t ht ↦ by
      have hsin := (abs_le.mp (Real.abs_sin_le_abs (x := t))).1
      rw [abs_of_nonneg ht] at hsin; nlinarith) hv

/-- Second-order trigonometric remainder: `|v * cos v - sin v| ≤ v ^ 2 / 2` for `v ≥ 0`. -/
theorem abs_mul_cos_sub_sin_le_sq_div_two {v : ℝ} (hv : 0 ≤ v) :
    |v * Real.cos v - Real.sin v| ≤ v ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun u ↦ u ^ 2 / 2) t t := fun t ↦
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  rw [abs_le]; constructor
  · exact le_on_Ici_of_deriv (by norm_num) (fun t ↦ (h1 t).neg) hasDerivAt_mul_cos_sub_sin
      (fun t ht ↦ by nlinarith [Real.sin_le_one t]) hv
  · exact le_on_Ici_of_deriv (by norm_num) hasDerivAt_mul_cos_sub_sin h1
      (fun t ht ↦ by nlinarith [Real.neg_one_le_sin t]) hv

private lemma sub_le_of_deriv_le_on_Icc {F F' G G' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF1 : F a = 0) (hG1 : G a = 0)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t) (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hbd : ∀ t ∈ Set.Ioo a b, F' t ≤ G' t) : F b ≤ G b := by
  have hmono : MonotoneOn (fun t ↦ G t - F t) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht ↦ ((hG t ht).sub (hF t ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ((hG t (interior_subset ht)).sub
        (hF t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have hd := ((hG t ⟨ht.1.le, ht.2.le⟩).sub (hF t ⟨ht.1.le, ht.2.le⟩)).deriv
        change deriv (fun t ↦ G t - F t) t = G' t - F' t at hd
        rw [hd]; exact sub_nonneg.mpr (hbd t ht))
  have hm := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  change G a - F a ≤ G b - F b at hm; linarith [hF1, hG1]

private lemma abs_sub_le_of_deriv_le_on_Icc {F F' G G' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF1 : F a = 0) (hG1 : G a = 0)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t) (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hbd : ∀ t ∈ Set.Ioo a b, |F' t| ≤ G' t) : |F b| ≤ G b :=
  abs_le.mpr
    ⟨neg_le.mp <| sub_le_of_deriv_le_on_Icc (F := fun t ↦ -F t) (F' := fun t ↦ -F' t) hab
        (by simp [hF1]) hG1 (fun t ht ↦ (hF t ht).neg) hG
        (fun t ht ↦ neg_le.mp (abs_le.mp (hbd t ht)).1),
     sub_le_of_deriv_le_on_Icc hab hF1 hG1 hF hG fun t ht ↦ (abs_le.mp (hbd t ht)).2⟩

private lemma abs_sub_le_of_deriv_le_on_Icc_anti {F F' G G' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF1 : F b = 0) (hG1 : G b = 0)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t) (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (G' t) t)
    (hbd : ∀ t ∈ Set.Ioo a b, |F' t| ≤ -G' t) : |F a| ≤ G a := by
  have h := abs_sub_le_of_deriv_le_on_Icc (F := fun t ↦ F (-t)) (F' := fun t ↦ -F' (-t))
    (G := fun t ↦ G (-t)) (G' := fun t ↦ -G' (-t)) (a := -b) (b := -a) (by linarith)
    (by simp [hF1]) (by simp [hG1])
    (fun t ht ↦ ((hF (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      (hasDerivAt_neg t)).congr_deriv (by ring))
    (fun t ht ↦ ((hG (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      (hasDerivAt_neg t)).congr_deriv (by ring))
    (fun t ht ↦ by rw [abs_neg]; exact hbd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  simpa using h

/-- Rademacher sine-perturbation bound:
`|sin (s * x) - sin s * x| ≤ (s ^ 3 / 6) * |x| * |x ^ 2 - 1|` for `s ≥ 0`. -/
theorem abs_sin_sub_sin_mul_le_cube {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    |Real.sin (s * x) - Real.sin s * x| ≤ (s ^ 3 / 6) * |x| * |x ^ 2 - 1| := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    rw [mul_neg, Real.sin_neg, mul_neg, neg_sq, abs_neg] at h
    rwa [show |-Real.sin (s * x) - -(Real.sin s * x)| = |Real.sin (s * x) - Real.sin s * x| by
      rw [← abs_neg]; ring_nf] at h
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [abs_of_nonneg hx]
    let f : ℝ → ℝ := fun t ↦ Real.sin (s * t) / t - Real.sin s
    let f' : ℝ → ℝ := fun t ↦ (s * t * Real.cos (s * t) - Real.sin (s * t)) / t ^ 2
    let g : ℝ → ℝ := fun t ↦ s ^ 3 / 6 * (t ^ 2 - 1); let g' : ℝ → ℝ := fun t ↦ s ^ 3 / 3 * t
    have hf_d : ∀ t : ℝ, t ≠ 0 → HasDerivAt f (f' t) t := fun t ht ↦ by
      have hnum : HasDerivAt (fun u : ℝ ↦ Real.sin (s * u)) (s * Real.cos (s * t)) t :=
        (((hasDerivAt_id t).const_mul s).sin).congr_deriv (by dsimp [id]; ring)
      exact ((hnum.div (hasDerivAt_id t) ht).sub_const (Real.sin s)).congr_deriv
        (by dsimp [f', id]; ring)
    have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
      (((hasDerivAt_pow 2 t).sub_const 1).const_mul (s ^ 3 / 6)).congr_deriv (by dsimp [g']; ring)
    have hbd : ∀ t : ℝ, 0 < t → |f' t| ≤ g' t := fun t ht ↦ by
      dsimp only [f', g']; rw [abs_div, abs_of_pos (sq_pos_of_pos ht)]
      exact (div_le_div_of_nonneg_right (abs_mul_cos_sub_sin_le_cube_div_three
        (mul_nonneg hs ht.le)) (sq_nonneg t)).trans_eq (by field_simp [ht.ne'])
    have hratio : |f x| ≤ (s ^ 3 / 6) * |x ^ 2 - 1| := by
      rcases le_total 1 x with h1x | hx1
      · exact (abs_sub_le_of_deriv_le_on_Icc h1x (by simp [f]) (by simp [g])
          (fun t ht ↦ hf_d t (by linarith [ht.1])) (fun t _ ↦ hg_d t)
          (fun t ht ↦ hbd t (by linarith [ht.1]))).trans_eq (by
            rw [abs_of_nonneg (sub_nonneg.mpr (by nlinarith : 1 ≤ x ^ 2))])
      · let G₂ : ℝ → ℝ := fun t ↦ s ^ 3 / 6 * (1 - t ^ 2)
        have hG₂_d : ∀ t : ℝ, HasDerivAt G₂ (-(s ^ 3 / 3 * t)) t := fun t ↦
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul
            (s ^ 3 / 6)).congr_deriv (by ring)
        exact (abs_sub_le_of_deriv_le_on_Icc_anti hx1 (by simp [f]) (by simp [G₂])
          (fun t ht ↦ hf_d t (by linarith [ht.1])) (fun t _ ↦ hG₂_d t)
          (fun t ht ↦ by have := hbd t (by linarith [ht.1]); dsimp only [g'] at this; linarith)
          ).trans_eq (by
            rw [abs_of_nonpos (sub_nonpos.mpr (by nlinarith : x ^ 2 ≤ 1))]; dsimp only [G₂]; ring)
    rw [show Real.sin (s * x) - Real.sin s * x = x * f x by dsimp only [f]; field_simp [hx_pos.ne'],
      abs_mul, abs_of_pos hx_pos]
    exact (mul_le_mul_of_nonneg_left hratio hx_pos.le).trans_eq (by ring)

private lemma abs_sin_sub_sin_mul_le_sq {s : ℝ} (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    |Real.sin (s * t) - Real.sin s * t| ≤ (s ^ 2 / 2) * t * |t - 1| := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let f : ℝ → ℝ := fun u ↦ Real.sin (s * u) / u
    let f' : ℝ → ℝ := fun u ↦ (s * u * Real.cos (s * u) - Real.sin (s * u)) / u ^ 2
    have hf_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Set.Ioi 0) u := fun u hu ↦ by
      have hnum : HasDerivAt (fun v : ℝ ↦ Real.sin (s * v)) (s * Real.cos (s * u)) u :=
        (((hasDerivAt_id u).const_mul s).sin).congr_deriv (by dsimp [id]; ring)
      exact ((hnum.div (hasDerivAt_id u) (Set.mem_Ioi.mp hu).ne').congr_deriv
        (by dsimp [f', id]; ring)).hasDerivWithinAt
    have hbd : ∀ u ∈ Set.Ioi (0 : ℝ), ‖f' u‖ ≤ s ^ 2 / 2 := fun u hu ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f']
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      rw [abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
      exact (div_le_div_of_nonneg_right (abs_mul_cos_sub_sin_le_sq_div_two
        (mul_nonneg hs hu_pos.le)) (sq_nonneg u)).trans_eq (by field_simp [hu_pos.ne'])
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_d hbd
      (convex_Ioi (0 : ℝ)) (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr ht_pos)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [show Real.sin (s * t) - Real.sin s * t =
      t * (f t - f 1) by dsimp [f]; field_simp [ht_pos.ne'],
      abs_mul, abs_of_pos ht_pos]
    exact (mul_le_mul_of_nonneg_left hmvt ht_pos.le).trans_eq (by ring)

/-- Rademacher cosine-perturbation bound for `s ≥ 0`. -/
theorem abs_cos_sub_cos_add_le_cube {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    |Real.cos (s * x) - Real.cos s + (s * Real.sin s / 2) * (x ^ 2 - 1)| ≤
      (s ^ 3 / 12) * (2 * |x| ^ 3 - 3 * x ^ 2 + 1) := by
  wlog hx : 0 ≤ x generalizing x
  · simpa only [mul_neg, Real.cos_neg, neg_sq, abs_neg] using this (-x) (by linarith)
  rw [abs_of_nonneg hx]
  let F : ℝ → ℝ := fun t ↦ Real.cos (s * t) - Real.cos s + (s * Real.sin s / 2) * (t ^ 2 - 1)
  let F' : ℝ → ℝ := fun t ↦ -s * (Real.sin (s * t) - Real.sin s * t)
  let G : ℝ → ℝ := fun t ↦ (s ^ 3 / 12) * (2 * t ^ 3 - 3 * t ^ 2 + 1)
  let G' : ℝ → ℝ := fun t ↦ (s ^ 3 / 2) * t * (t - 1)
  have hF_d : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.cos (s * u) - Real.cos s) (-s * Real.sin (s * t)) t :=
      ((((hasDerivAt_id t).const_mul s).cos).sub_const (Real.cos s)).congr_deriv
        (by dsimp [id]; ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ (s * Real.sin s / 2) * (u ^ 2 - 1)) (s * Real.sin s * t) t :=
      (((hasDerivAt_pow 2 t).sub_const 1).const_mul (s * Real.sin s / 2)).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by dsimp [F']; ring)
  have hG_d : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦
    ((((hasDerivAt_pow 3 t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 3)).add_const 1
      |>.const_mul (s ^ 3 / 12)).congr_deriv (by dsimp [G']; ring)
  have hbd : ∀ t : ℝ, 0 ≤ t → |F' t| ≤ (s ^ 3 / 2) * t * |t - 1| := fun t ht ↦ by
    dsimp only [F']; rw [abs_mul, abs_neg, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_mul_le_sq hs ht) hs).trans_eq (by ring)
  rcases le_total 1 x with h1x | hx1
  · exact abs_sub_le_of_deriv_le_on_Icc h1x (by simp [F]) (by norm_num [G])
      (fun t _ ↦ hF_d t) (fun t _ ↦ hG_d t) (fun t ht ↦ by
        have := hbd t (by linarith [ht.1]); rwa [abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at this)
  · exact abs_sub_le_of_deriv_le_on_Icc_anti hx1 (by simp [F]) (by norm_num [G])
      (fun t _ ↦ hF_d t) (fun t _ ↦ hG_d t) (fun t ht ↦ by
        have := hbd t (hx.trans ht.1.le); rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)] at this
        dsimp only [G']; linarith)

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ; set B := ∫ x, (g x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hf2).mp hA0.symm
    have hfg_ae : ∀ᵐ x ∂μ, f x * g x = 0 := by
      filter_upwards [hae] with x hx; simp [sq_eq_zero_iff.mp hx]
    rw [integral_congr_ae hfg_ae, integral_zero]; positivity
  · rcases eq_or_lt_of_le hB with hB0 | hB_pos
    · have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (g x)) hg2).mp hB0.symm
      have hfg_ae : ∀ᵐ x ∂μ, f x * g x = 0 := by
        filter_upwards [hae] with x hx; simp [sq_eq_zero_iff.mp hx]
      rw [integral_congr_ae hfg_ae, integral_zero]; positivity
    · set sA := Real.sqrt A; set sB := Real.sqrt B
      have hsA : 0 < sA := Real.sqrt_pos.mpr hA_pos; have hsB : 0 < sB := Real.sqrt_pos.mpr hB_pos
      have hmono := integral_mono (hfg.const_mul (2 * (sA * sB)))
        ((hf2.const_mul (sB ^ 2)).add (hg2.const_mul (sA ^ 2)))
        fun x ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (sB * f x - sA * g x)]
      have hadd := integral_add (hf2.const_mul (sB ^ 2)) (hg2.const_mul (sA ^ 2))
      dsimp only [Pi.add_apply] at hmono
      rw [integral_const_mul, hadd, integral_const_mul, integral_const_mul] at hmono
      change 2 * (sA * sB) * ∫ x, f x * g x ∂μ ≤ sB ^ 2 * A + sA ^ 2 * B at hmono
      rw [← Real.sq_sqrt hA, ← Real.sq_sqrt hB] at hmono
      exact le_of_mul_le_mul_left (by linarith) (mul_pos two_pos (mul_pos hsA hsB))

private lemma integrable_abs_mul_abs_sq_sub_one {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) :
    Integrable (fun x : ℝ ↦ |x| * |x ^ 2 - 1|) μ := by
  refine (hint.add (integrable_abs_of_integrable_abs_cube hint)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
    have := abs_sub (x ^ 2) 1; rw [abs_of_nonneg (sq_nonneg x), abs_one] at this; exact this
  have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg x)
  have hcube : |x| * x ^ 2 = |x| ^ 3 := by rw [← sq_abs x]; ring
  change |x| * |x ^ 2 - 1| ≤ |x| ^ 3 + |x|; linarith

private lemma integral_two_abs_cube_sub_three_sq_add_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∫ x : ℝ, (2 * |x| ^ 3 - 3 * x ^ 2 + 1) ∂μ = 2 * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) := by
  have hsq := integrable_sq_of_integrable_abs_cube hint
  have h1 := integral_add ((hint.const_mul 2).sub (hsq.const_mul 3)) (integrable_const (1 : ℝ))
  have h2 := integral_sub (hint.const_mul 2) (hsq.const_mul 3)
  simp only [Pi.sub_apply] at h1 h2
  rw [h1, h2, integral_const_mul, integral_const_mul, hvar, integral_const]; simp; ring

/-- Moment inequality for `|x| * |x ^ 2 - 1|`:
`∫ x, |x| * |x ^ 2 - 1| ∂μ ≤ √((∫ x, |x| ^ 3 ∂μ - 1) * (∫ x, |x| ^ 3 ∂μ + 2))`. -/
theorem integral_abs_mul_abs_sq_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∫ x : ℝ, |x| * |x ^ 2 - 1| ∂μ ≤
      Real.sqrt (((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) * ((∫ x : ℝ, |x| ^ 3 ∂μ) + 2)) := by
  have hsq := integrable_sq_of_integrable_abs_cube hint
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (2 * |x| ^ 3 - 3 * x ^ 2 + 1)
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (|x| ^ 3 / 2 + x ^ 2)
  have hf_sq_eq : ∀ x : ℝ, 0 ≤ 2 * |x| ^ 3 - 3 * x ^ 2 + 1 := fun x ↦ by
    rw [show 2 * |x| ^ 3 - 3 * x ^ 2 + 1 = (|x| - 1) ^ 2 * (2 * |x| + 1) by rw [← sq_abs x]; ring]
    positivity
  have hpt : ∀ x : ℝ, |x| * |x ^ 2 - 1| ≤ f x * g x := fun x ↦ by
    have hdiff : (2 * |x| ^ 3 - 3 * x ^ 2 + 1) * (|x| ^ 3 / 2 + x ^ 2) -
        (|x| * |x ^ 2 - 1|) ^ 2 = (|x| - 1) ^ 2 * |x| ^ 3 / 2 := by
      rw [mul_pow, sq_abs, sq_abs, ← sq_abs x]; ring
    calc |x| * |x ^ 2 - 1| = Real.sqrt ((|x| * |x ^ 2 - 1|) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((2 * |x| ^ 3 - 3 * x ^ 2 + 1) * (|x| ^ 3 / 2 + x ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith [show 0 ≤ (|x| - 1) ^ 2 * |x| ^ 3 / 2 by positivity])
      _ = f x * g x := Real.sqrt_mul (hf_sq_eq x) _
  have hf_eq : (fun x : ℝ ↦ (f x) ^ 2) = fun x ↦ 2 * |x| ^ 3 - 3 * x ^ 2 + 1 :=
    funext fun x ↦ Real.sq_sqrt (hf_sq_eq x)
  have hg_eq : (fun x : ℝ ↦ (g x) ^ 2) = fun x ↦ |x| ^ 3 / 2 + x ^ 2 :=
    funext fun x ↦ Real.sq_sqrt (by positivity)
  have hf2 : Integrable (fun x : ℝ ↦ (f x) ^ 2) μ :=
    hf_eq ▸ ((hint.const_mul 2).sub (hsq.const_mul 3)).add (integrable_const 1)
  have hg2 : Integrable (fun x : ℝ ↦ (g x) ^ 2) μ := hg_eq ▸ (hint.div_const 2).add hsq
  have hfg : Integrable (fun x : ℝ ↦ f x * g x) μ :=
    ((hf2.add hg2).div_const 2).mono'
      ((by fun_prop : Continuous f).mul (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        change f x * g x ≤ (f x ^ 2 + g x ^ 2) / 2; nlinarith [sq_nonneg (f x - g x)])
  have hmono_int := integral_mono (integrable_abs_mul_abs_sq_sub_one hint) hfg hpt
  have hcs := integral_mul_le_sqrt_mul_sqrt hf2 hg2 hfg
  have hIf : ∫ x : ℝ, (f x) ^ 2 ∂μ = 2 * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) := by
    rw [hf_eq, integral_two_abs_cube_sub_three_sq_add_one hint hvar]
  have hIg : ∫ x : ℝ, (g x) ^ 2 ∂μ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 2) / 2 := by
    rw [hg_eq, integral_add (hint.div_const 2) hsq, integral_div, hvar]; ring
  rw [hIf, hIg, ← Real.sqrt_mul (by linarith [one_le_integral_abs_cube hint hvar])] at hcs
  exact hmono_int.trans <| hcs.trans_eq <| by congr 1; ring

/-- Rademacher bound for the imaginary part of the characteristic function:
`|(charFun μ s).im| ≤ (s ^ 3 / 6) * √((∫ |x| ^ 3 ∂μ - 1) * (∫ |x| ^ 3 ∂μ + 2))`. -/
theorem abs_im_charFun_le_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) {s : ℝ} (hs : 0 ≤ s) :
    |(charFun μ s).im| ≤
      (s ^ 3 / 6) * Real.sqrt (((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) * ((∫ x : ℝ, |x| ^ 3 ∂μ) + 2)) := by
  rw [im_charFun_eq_integral_sin]
  have hlin := (integrable_id_of_integrable_abs_cube hint).const_mul (Real.sin s)
  have hsub : ∫ x : ℝ, Real.sin (s * x) ∂μ = ∫ x : ℝ, (Real.sin (s * x) - Real.sin s * x) ∂μ := by
    rw [integral_sub (integrable_sin_mul s) hlin, integral_const_mul, hmean, mul_zero, sub_zero]
  rw [hsub]
  calc |∫ x : ℝ, (Real.sin (s * x) - Real.sin s * x) ∂μ|
      ≤ ∫ x : ℝ, |Real.sin (s * x) - Real.sin s * x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, (s ^ 3 / 6) * (|x| * |x ^ 2 - 1|) ∂μ :=
        integral_mono ((integrable_sin_mul s).sub hlin).abs
          ((integrable_abs_mul_abs_sq_sub_one hint).const_mul (s ^ 3 / 6))
          fun x ↦ (abs_sin_sub_sin_mul_le_cube hs x).trans_eq (by ring)
    _ = (s ^ 3 / 6) * ∫ x : ℝ, |x| * |x ^ 2 - 1| ∂μ := integral_const_mul _ _
    _ ≤ (s ^ 3 / 6) * Real.sqrt (((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) * ((∫ x : ℝ, |x| ^ 3 ∂μ) + 2)) :=
        mul_le_mul_of_nonneg_left (integral_abs_mul_abs_sq_sub_one_le hint hvar) (by positivity)

/-- Rademacher bound for the real part of the characteristic function:
`|(charFun μ s).re - cos s| ≤ (s ^ 3 / 6) * (∫ |x| ^ 3 ∂μ - 1)`. -/
theorem abs_re_charFun_sub_cos_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    |(charFun μ s).re - Real.cos s| ≤ (s ^ 3 / 6) * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) := by
  rw [re_charFun_eq_integral_cos]
  have hsq := integrable_sq_of_integrable_abs_cube hint
  have hc1 : Integrable (fun _ : ℝ ↦ Real.cos s) μ := integrable_const _
  have hquad : Integrable (fun x : ℝ ↦ (s * Real.sin s / 2) * (x ^ 2 - 1)) μ :=
    (hsq.sub (integrable_const 1)).const_mul (s * Real.sin s / 2)
  have hzero : ∫ x : ℝ, (s * Real.sin s / 2) * (x ^ 2 - 1) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hsq (integrable_const 1), hvar, integral_const]
    simp [Measure.real_def]
  have hsub : (∫ x : ℝ, Real.cos (s * x) ∂μ) - Real.cos s =
      ∫ x : ℝ, (Real.cos (s * x) - Real.cos s + (s * Real.sin s / 2) * (x ^ 2 - 1)) ∂μ := by
    have h1 := integral_add ((integrable_cos_mul s).sub hc1) hquad
    have h2 := integral_sub (integrable_cos_mul s) hc1
    simp only [Pi.sub_apply] at h1 h2
    have hcos_eq : ∫ _ : ℝ, Real.cos s ∂μ = Real.cos s := by simp [Measure.real_def]
    linarith
  have hdom : Integrable (fun x : ℝ ↦ (s ^ 3 / 12) * (2 * |x| ^ 3 - 3 * x ^ 2 + 1)) μ :=
    (((hint.const_mul 2).sub (hsq.const_mul 3)).add (integrable_const 1)).const_mul (s ^ 3 / 12)
  rw [hsub]
  calc |∫ x : ℝ, (Real.cos (s * x) - Real.cos s + (s * Real.sin s / 2) * (x ^ 2 - 1)) ∂μ|
      ≤ ∫ x : ℝ, |Real.cos (s * x) - Real.cos s + (s * Real.sin s / 2) * (x ^ 2 - 1)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ, (s ^ 3 / 12) * (2 * |x| ^ 3 - 3 * x ^ 2 + 1) ∂μ :=
        integral_mono (((integrable_cos_mul s).sub hc1).add hquad).abs hdom
          (abs_cos_sub_cos_add_le_cube hs)
    _ = (s ^ 3 / 12) * ∫ x : ℝ, (2 * |x| ^ 3 - 3 * x ^ 2 + 1) ∂μ := integral_const_mul _ _
    _ = (s ^ 3 / 6) * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) := by
        rw [integral_two_abs_cube_sub_three_sq_add_one hint hvar]; ring

/-- Rademacher-perturbation modulus bound for `‖charFun μ s‖` when `s ≥ 0`. -/
theorem norm_charFun_le_rademacher {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖charFun μ s‖ ≤
      Real.sqrt ((|Real.cos s| + (s ^ 3 / 6) * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1)) ^ 2 +
        ((s ^ 3 / 6) *
          Real.sqrt (((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) * ((∫ x : ℝ, |x| ^ 3 ∂μ) + 2))) ^ 2) := by
  have hre : |(charFun μ s).re| ≤ |Real.cos s| + (s ^ 3 / 6) * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) := by
    calc |(charFun μ s).re| = |Real.cos s + ((charFun μ s).re - Real.cos s)| := by ring_nf
      _ ≤ |Real.cos s| + |(charFun μ s).re - Real.cos s| := abs_add_le _ _
      _ ≤ |Real.cos s| + (s ^ 3 / 6) * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) :=
        add_le_add_right (abs_re_charFun_sub_cos_le hint hvar hs) _
  have him := abs_im_charFun_le_sqrt hint hmean hvar hs
  have hre_sq : (charFun μ s).re ^ 2 ≤
      (|Real.cos s| + (s ^ 3 / 6) * ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1)) ^ 2 := by
    rw [← sq_abs (charFun μ s).re]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him_sq : (charFun μ s).im ^ 2 ≤ ((s ^ 3 / 6) *
      Real.sqrt (((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) * ((∫ x : ℝ, |x| ^ 3 ∂μ) + 2))) ^ 2 := by
    rw [← sq_abs (charFun μ s).im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
  exact Real.sqrt_le_sqrt (add_le_add hre_sq him_sq)

/-! ### Section 5: Sharp Single-Step and Power Difference Bounds -/

/-- Comparison between `cos s` and `exp (-(s ^ 2 / 2))`:
`|cos s - exp (-(s ^ 2 / 2))| ≤ s ^ 4 / 12`. -/
theorem abs_cos_sub_exp_neg_half_sq_le (s : ℝ) :
    |Real.cos s - Real.exp (-(s ^ 2 / 2))| ≤ s ^ 4 / 12 := by
  wlog hs : 0 ≤ s generalizing s
  · simpa only [Real.cos_neg, neg_sq, show (-s) ^ 4 = s ^ 4 by ring] using this (-s) (by linarith)
  have h_upper : Real.cos s - Real.exp (-(s ^ 2 / 2)) ≤ s ^ 4 / 12 := by
    linarith [cos_le_one_sub_sq_div_two_add_pow_four_div_24 s,
      Real.add_one_le_exp (-(s ^ 2 / 2)), show 0 ≤ s ^ 4 by positivity]
  have h_lower : Real.exp (-(s ^ 2 / 2)) - Real.cos s ≤ s ^ 4 / 12 := by
    by_cases hs2 : 2 ≤ s
    · have hexp_le : Real.exp (-(s ^ 2 / 2)) ≤ 1 / 3 := by
        have h1 : Real.exp (-(s ^ 2 / 2)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by nlinarith)
        have h2 : (5 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        rw [Real.exp_neg 2] at h1
        exact h1.trans ((inv_anti₀ (by norm_num) h2).trans (by norm_num))
      have h4 : (4 : ℝ) ≤ s ^ 2 := by nlinarith
      have : (16 : ℝ) ≤ s ^ 4 := by nlinarith
      linarith [Real.neg_one_le_cos s]
    · push Not at hs2
      let g : ℝ → ℝ := fun t ↦ t ^ 4 / 12 - (Real.exp (-(t ^ 2 / 2)) - Real.cos t)
      let g' : ℝ → ℝ := fun t ↦ t ^ 3 / 3 + t * Real.exp (-(t ^ 2 / 2)) - Real.sin t
      have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
        (((hasDerivAt_pow 4 t).div_const 12).sub
          (((((hasDerivAt_pow 2 t).div_const 2).neg).exp).sub (Real.hasDerivAt_cos t))
          ).congr_deriv (by dsimp [g']; norm_num; ring)
      have hmono : MonotoneOn g (Set.Icc 0 2) := monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
        (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hg_d t).deriv]
          have ht0 : 0 ≤ t := ht.1.le; have ht2 : t ≤ 2 := ht.2.le
          have hp : ∀ y : ℝ, HasDerivAt (fun u ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6)
              (-(1 - y + y ^ 2 / 2)) y := fun y ↦
            ((((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add
              ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)
              ).congr_deriv (by norm_num; ring)
          have he : ∀ y : ℝ, HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-y)) y := fun y ↦
            ((hasDerivAt_neg y).exp).congr_deriv (by ring)
          have h3 := le_on_Ici_of_deriv (by norm_num) hp he
            (fun y hy ↦ by linarith [(exp_neg_sub_one_add_bounds hy).2]) (by positivity : 0 ≤
              t ^ 2 / 2)
          have hexp_lb : 1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48 ≤ Real.exp (-(t ^ 2 / 2)) := by
            linarith [show 1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 =
              1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48 by ring]
          have hsin_ub : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
            have h5 := (cos_sin_taylor_bounds 1 t ht0).2.1
            simp only [sinTaylor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h5
            linarith
          have hmul := mul_le_mul_of_nonneg_left hexp_lb ht0
          have hpoly := mul_nonneg (pow_nonneg ht0 5) (by nlinarith : 0 ≤ 7 / 60 - t ^ 2 / 48)
          dsimp only [g']; linarith
      have hgs := hmono ⟨le_rfl, by norm_num⟩ ⟨hs, hs2.le⟩ hs
      simp only [g] at hgs; norm_num at hgs; linarith
  rw [abs_le]; constructor <;> linarith

/-- Hypotenuse single-step Gaussian comparison bound for `s ≥ 0`. -/
theorem norm_charFun_sub_exp_le_hypot {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤
      Real.sqrt (((1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * s ^ 3) ^ 2 + (s ^ 4 / 8) ^ 2) := by
  let w : ℂ := charFun μ s - (1 - (s : ℂ) ^ 2 / 2)
  let δ : ℝ := Real.exp (-(s ^ 2 / 2)) - (1 - s ^ 2 / 2)
  have hw_re : 0 ≤ w.re := by
    rw [show w.re = (charFun μ s).re - (1 - s ^ 2 / 2) by simp [w, ← Complex.ofReal_pow],
      re_charFun_eq_integral_cos]
    have hsq := integrable_sq_of_integrable_abs_cube hint
    have hmono := integral_mono ((integrable_const 1).sub (hsq.const_mul (s ^ 2 / 2)))
      (integrable_cos_mul s) fun x ↦ by
        change 1 - s ^ 2 / 2 * x ^ 2 ≤ Real.cos (s * x)
        linarith [one_sub_sq_div_two_le_cos (s * x),
          show (s * x) ^ 2 / 2 = (s ^ 2 / 2) * x ^ 2 by ring]
    have hsub := integral_sub (integrable_const 1 (μ := μ)) (hsq.const_mul (s ^ 2 / 2))
    simp only [Pi.sub_apply] at hmono hsub
    rw [hsub, integral_const_mul, hvar, integral_const] at hmono
    simp [Measure.real_def] at hmono; linarith
  have hw_norm : ‖w‖ ≤ (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * s ^ 3 := by
    have h := norm_charFun_sub_quadratic_le hint hmean hvar s; rwa [abs_of_nonneg hs] at h
  have hδ := exp_neg_sub_one_add_bounds (a := s ^ 2 / 2) (by positivity)
  have hδ0 : 0 ≤ δ := hδ.1; have hδ_ub : δ ≤ s ^ 4 / 8 := hδ.2.trans_eq (by ring)
  have heq : charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2)) = w - (δ : ℂ) := by
    dsimp only [w, δ]; rw [show -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]; push_cast; ring
  have hnorm_sq : ‖w - (δ : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * δ * w.re + δ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]; ring
  have hprod_nn : 0 ≤ 2 * δ * w.re := mul_nonneg (mul_nonneg (by norm_num) hδ0) hw_re
  rw [heq, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by
    linarith [pow_le_pow_left₀ (norm_nonneg w) hw_norm 2, pow_le_pow_left₀ hδ0 hδ_ub 2])

/-- Fifth-power single-step Gaussian comparison bound for `s ≥ 0`. -/
theorem norm_charFun_sub_exp_le_add_pow_five {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤
      (1 / 6 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) * s ^ 3 +
        (3 / 64 : ℝ) * (s ^ 5 / (∫ x : ℝ, |x| ^ 3 ∂μ)) := by
  have hhyp := norm_charFun_sub_exp_le_hypot hint hmean hvar hs
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ; have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · set A := (1 / 6 : ℝ) * β3 * s ^ 3; set B := s ^ 4 / 8; have hA : 0 < A := by positivity
    have hR : Real.sqrt (A ^ 2 + B ^ 2) ≤ A + B ^ 2 / (2 * A) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have : (A + B ^ 2 / (2 * A)) ^ 2 = A ^ 2 + B ^ 2 + (B ^ 2 / (2 * A)) ^ 2 := by
          field_simp [hA.ne']; ring
        linarith [sq_nonneg (B ^ 2 / (2 * A))]⟩
    have hid2 : B ^ 2 / (2 * A) = (3 / 64 : ℝ) * (s ^ 5 / β3) := by
      dsimp only [A, B]; field_simp [hs_pos.ne', (show 0 < β3 by linarith).ne']; ring
    linarith [hhyp, hR]

/-- Rademacher single-step Gaussian comparison bound for `s ≥ 0`. -/
theorem norm_charFun_sub_exp_le_rademacher {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤ (s ^ 3 / 6) *
        Real.sqrt (((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) * (2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 1)) + s ^ 4 / 12 := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ; have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have h1 : ‖charFun μ s - (Real.cos s : ℂ)‖ ≤
      (s ^ 3 / 6) * Real.sqrt ((β3 - 1) * (2 * β3 + 1)) := by
    have hre_sq := pow_le_pow_left₀ (abs_nonneg _) (abs_re_charFun_sub_cos_le hint hvar hs) 2
    have him_sq := pow_le_pow_left₀ (abs_nonneg _) (abs_im_charFun_le_sqrt hint hmean hvar hs) 2
    rw [sq_abs] at hre_sq him_sq
    have hrhs_eq : ((s ^ 3 / 6) * (β3 - 1)) ^ 2 +
        ((s ^ 3 / 6) * Real.sqrt ((β3 - 1) * (β3 + 2))) ^ 2 =
        ((s ^ 3 / 6) * Real.sqrt ((β3 - 1) * (2 * β3 + 1))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]; ring
    have hnsq : ‖charFun μ s - (Real.cos s : ℂ)‖ ^ 2 ≤
        ((s ^ 3 / 6) * Real.sqrt ((β3 - 1) * (2 * β3 + 1))) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
        ← sq]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (by positivity : 0 ≤ (s ^ 3 / 6) * Real.sqrt ((β3 - 1) * (2 * β3 + 1)))]
    exact Real.sqrt_le_sqrt hnsq
  have h2 : ‖(Real.cos s : ℂ) - Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤ s ^ 4 / 12 := by
    rw [show -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_cos_sub_exp_neg_half_sq_le s
  rw [show charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2)) = (charFun μ s - (Real.cos s : ℂ)) +
    ((Real.cos s : ℂ) - Complex.exp (-((s : ℂ) ^ 2 / 2))) by ring]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Arithmetic-mean power-difference telescoping inequality in `ℂ`:
`‖z ^ n - w ^ n‖ ≤ (n / 2) * (‖z‖ ^ (n - 1) + ‖w‖ ^ (n - 1)) * ‖z - w‖` for `1 ≤ n`. -/
theorem norm_pow_sub_pow_le_am (z w : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖z ^ n - w ^ n‖ ≤ ((n : ℝ) / 2) * (‖z‖ ^ (n - 1) + ‖w‖ ^ (n - 1)) * ‖z - w‖ := by
  cases n with
  | zero => exact absurd hn (by norm_num)
  | succ m =>
    have hgeom : z ^ (m + 1) - w ^ (m + 1) =
        (z - w) * ∑ k ∈ Finset.range (m + 1), z ^ k * w ^ (m - k) := by
      rw [mul_comm]; exact (geom_sum₂_mul z w (m + 1)).symm
    set a := ‖z‖; set b := ‖w‖
    have hpair : ∀ k ∈ Finset.range (m + 1),
        a ^ k * b ^ (m - k) + a ^ (m - k) * b ^ k ≤ a ^ m + b ^ m := fun k hk ↦ by
      have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdiff_nn : 0 ≤ (a ^ (m - k) - b ^ (m - k)) * (a ^ k - b ^ k) := by
        rcases le_total a b with hab | hba
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg z) hab _))
            (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg z) hab _))
        · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg w) hba _))
            (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg w) hba _))
      have hpow1 : a ^ (m - k) * a ^ k = a ^ m := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      have hpow2 : b ^ (m - k) * b ^ k = b ^ m := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      nlinarith
    have hrefl : ∑ k ∈ Finset.range (m + 1), a ^ (m - k) * b ^ k =
        ∑ k ∈ Finset.range (m + 1), a ^ k * b ^ (m - k) := by
      rw [← Finset.sum_range_reflect (fun k ↦ a ^ k * b ^ (m - k)) (m + 1)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have hsum_bd := Finset.sum_le_sum hpair
    rw [Finset.sum_add_distrib, hrefl, ← two_mul] at hsum_bd
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_bd
    have hnorm_sum : ‖∑ k ∈ Finset.range (m + 1), z ^ k * w ^ (m - k)‖ ≤
        (((m + 1 : ℕ) : ℝ) / 2) * (a ^ m + b ^ m) :=
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_mul, norm_pow, norm_pow])).trans (by linarith)
    rw [hgeom, norm_mul, Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _)).trans_eq (by ring)

/-- Second-order exponential upper bound on `[0, 1)`:
`1 - x ≤ exp (-(x + x ^ 2 / 2))` for `x ∈ Set.Ico 0 1`. -/
theorem one_sub_le_exp_neg_sub_half_sq {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    1 - x ≤ Real.exp (-(x + x ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hg_d : ∀ t : ℝ, HasDerivAt g (-(t ^ 2) * Real.exp (t + t ^ 2 / 2)) t := fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
      (((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).exp)).congr_deriv
      (by dsimp [id]; norm_num; ring)
  have hgx := antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg_d t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by
      rw [(hg_d t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (Real.exp_pos _).le)
    ⟨le_rfl, one_pos⟩ hx hx.1
  simp only [g, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Real.exp_zero, mul_one] at hgx
  rw [Real.exp_neg, ← one_div]; exact (le_div_iff₀ (Real.exp_pos _)).mpr hgx

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
