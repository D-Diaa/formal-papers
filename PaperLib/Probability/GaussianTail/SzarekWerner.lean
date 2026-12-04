module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Szarek–Werner Upper Bounds, Inverse Mills Monotonicity, and Gaussian Quantile Bridges

This module extends `PaperLib.Probability.GaussianTail.MillsRatio` with three sharp analytic
components on top of `ProbabilityTheory.gaussianQ`, `ProbabilityTheory.millsRatio`, and `TauCeti`'s
standard Gaussian quantile formula:

1. **Szarek–Werner upper bound**: $R(x) < 4 / (3x + \sqrt{x^2 + 8})$ and
   $Q(x) < 4\phi(x) / (3x + \sqrt{x^2 + 8})$ for all $x > -1$, together with a domain-sharpness
   counterexample at $x = -2 < -1$.
2. **Inverse Mills ratio monotonicity**: global strict increase of $x \mapsto x R(x)$ on
   $\mathbb{R}$ and strict decrease of $x \mapsto \phi(x) / (x Q(x))$ on $(0, \infty)$.
3. **Standard Gaussian quantile bridges**: value at $1 / 2$, reflection antisymmetry
   $z(1 - u) = -z(u)$, upper-tail evaluations $Q(-z(u)) = u$ and $Q(z(u)) = 1 - u$, and strict
   negativity of $z(u)$ on $(0, 1 / 2)$.

## Main declarations

- `ProbabilityTheory.millsRatio_lt_szarekWerner`, `ProbabilityTheory.millsRatio_le_szarekWerner`,
  `ProbabilityTheory.gaussianQ_lt_szarekWerner`, `ProbabilityTheory.gaussianQ_le_szarekWerner`,
  `ProbabilityTheory.not_millsRatio_le_szarekWerner_neg_two`,
  `ProbabilityTheory.not_gaussianQ_le_szarekWerner_neg_two`: Szarek–Werner upper bounds on
  $(-1, \infty)$ and negative-axis counterexample at $x = -2$.
- `ProbabilityTheory.strictMono_mul_millsRatio`,
  `ProbabilityTheory.strictAntiOn_gaussianPDFReal_div_mul_gaussianQ`: strict increase of
  $x \mapsto x R(x)$ on $\mathbb{R}$ and strict decrease of $\phi(x) / (x Q(x))$ on $(0, \infty)$.
- `ProbabilityTheory.quantile_gaussianReal_zero_one_half`,
  `ProbabilityTheory.quantile_gaussianReal_zero_one_one_sub`,
  `ProbabilityTheory.gaussianQ_neg_quantile_gaussianReal`,
  `ProbabilityTheory.gaussianQ_quantile_gaussianReal`,
  `ProbabilityTheory.quantile_gaussianReal_zero_one_lt_zero`: standard Gaussian quantile symmetry,
  tail bridges, and sign on $(0, 1 / 2)$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Szarek–Werner upper bound -/

private lemma szarekWernerDen_pos {x : ℝ} (hx : -1 < x) :
    0 < 3 * x + Real.sqrt (x ^ 2 + 8) := by
  by_cases hx0 : 0 ≤ x
  · exact add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  · have hxlt : x < 0 := lt_of_not_ge hx0
    have hsq : (-3 * x) ^ 2 < x ^ 2 + 8 := by
      have hprod : 0 < 8 * (1 - x) * (1 + x) := by nlinarith
      linarith
    linarith [Real.lt_sqrt_of_sq_lt hsq]

private lemma szarekWerner_diff_hasDerivAt {t : ℝ} (ht : -1 < t) :
    HasDerivAt
      (fun u ↦ 4 / (3 * u + Real.sqrt (u ^ 2 + 8)) * gaussianPDFReal 0 1 u - gaussianQ u)
      ((2 * t * (t ^ 2 + 6) - 2 * (t ^ 2 + 2) * Real.sqrt (t ^ 2 + 8)) /
        (Real.sqrt (t ^ 2 + 8) * (3 * t + Real.sqrt (t ^ 2 + 8)) ^ 2) *
        gaussianPDFReal 0 1 t) t := by
  set s : ℝ := Real.sqrt (t ^ 2 + 8)
  set d : ℝ := 3 * t + s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hd_pos : 0 < d := szarekWernerDen_pos ht
  have hs_sq : s ^ 2 = t ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 8) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 8
  have hs_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 8)) (t / s) t :=
    (h1.sqrt (by positivity)).congr_deriv
      (by rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs_pos.ne') hs_pos.ne']; ring)
  have hd_d : HasDerivAt (fun u : ℝ ↦ 3 * u + Real.sqrt (u ^ 2 + 8)) (3 + t / s) t :=
    (((hasDerivAt_id' t).const_mul 3).fun_add hs_d).congr_deriv (by ring)
  have hg_d : HasDerivAt (fun u : ℝ ↦ 4 / (3 * u + Real.sqrt (u ^ 2 + 8)))
      (-(4 * (3 + t / s)) / d ^ 2) t :=
    ((hasDerivAt_const t (4 : ℝ)).fun_div hd_d hd_pos.ne').congr_deriv (by ring)
  refine ((hg_d.fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t)).fun_sub
    (hasDerivAt_gaussianQ t)).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  set φ : ℝ := gaussianPDFReal 0 1 t
  have hden_ne : s * d ^ 2 ≠ 0 := by positivity
  rw [show -(4 * (3 + t / s)) / d ^ 2 * φ + 4 / d * (-t * φ) - -φ =
    (-(4 * (3 + t / s)) / d ^ 2 - 4 * t / d + 1) * φ by ring]
  congr 1
  rw [eq_div_iff hden_ne]
  have hd_sq : d ^ 2 = 9 * t ^ 2 + 6 * t * s + (t ^ 2 + 8) := by
    dsimp only [d]; linear_combination hs_sq
  have hcube : s * d ^ 2 = s * (10 * t ^ 2 + 8) + 6 * t * (t ^ 2 + 8) := by
    rw [hd_sq]; linear_combination 6 * t * hs_sq
  have hid : (-(4 * (3 + t / s)) / d ^ 2 - 4 * t / d + 1) * (s * d ^ 2) =
      -4 * (3 * s + t / s * s) - 4 * t * s * d + s * d ^ 2 := by
    field_simp [hs_pos.ne', hd_pos.ne']
  rw [hid, div_mul_cancel₀ t hs_pos.ne', hcube]
  dsimp only [d]
  linear_combination -4 * t * hs_sq

private lemma szarekWerner_diff_pos {x : ℝ} (hx : -1 < x) :
    0 < 4 / (3 * x + Real.sqrt (x ^ 2 + 8)) * gaussianPDFReal 0 1 x - gaussianQ x := by
  let D : ℝ → ℝ := fun u ↦
    4 / (3 * u + Real.sqrt (u ^ 2 + 8)) * gaussianPDFReal 0 1 u - gaussianQ u
  have hderiv : ∀ u ∈ interior (Set.Ioi (-1 : ℝ)), HasDerivWithinAt D
      ((2 * u * (u ^ 2 + 6) - 2 * (u ^ 2 + 2) * Real.sqrt (u ^ 2 + 8)) /
        (Real.sqrt (u ^ 2 + 8) * (3 * u + Real.sqrt (u ^ 2 + 8)) ^ 2) *
        gaussianPDFReal 0 1 u) (interior (Set.Ioi (-1))) u := by
    intro u hu
    rw [interior_Ioi] at hu
    exact (szarekWerner_diff_hasDerivAt hu).hasDerivWithinAt
  have hcont : ContinuousOn D (Set.Ioi (-1)) :=
    fun u hu ↦ (szarekWerner_diff_hasDerivAt hu).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn D (Set.Ioi (-1)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi (-1)) hcont hderiv fun u hu ↦ ?_
    rw [interior_Ioi] at hu
    set s : ℝ := Real.sqrt (u ^ 2 + 8)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hd_pos : 0 < 3 * u + s := szarekWernerDen_pos hu
    have hφ_pos : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
    have hs_sq : s ^ 2 = u ^ 2 + 8 := Real.sq_sqrt (by positivity)
    have hsq_lt : (2 * u * (u ^ 2 + 6)) ^ 2 < (2 * (u ^ 2 + 2) * s) ^ 2 := by
      have hdiff : (2 * (u ^ 2 + 2) * s) ^ 2 - (2 * u * (u ^ 2 + 6)) ^ 2 = 128 := by
        linear_combination (2 * (u ^ 2 + 2)) ^ 2 * hs_sq
      linarith
    have habs := sq_lt_sq.mp hsq_lt
    rw [abs_of_pos (by positivity : 0 < 2 * (u ^ 2 + 2) * s)] at habs
    have hnum_neg : 2 * u * (u ^ 2 + 6) - 2 * (u ^ 2 + 2) * s < 0 := by
      linarith [le_abs_self (2 * u * (u ^ 2 + 6))]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg (by positivity)) hφ_pos
  have hlim : Tendsto D atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_atTop_atBot.mpr fun b ↦ ?_)
      refine ⟨Real.sqrt (2 * max (-b) 0), fun u hu ↦ ?_⟩
      have hsq : 2 * max (-b) 0 ≤ u ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2)
      linarith [le_max_left (-b) 0]
    have hterm1 : Tendsto (fun u ↦ 4 / (3 * u + Real.sqrt (u ^ 2 + 8)) * gaussianPDFReal 0 1 u)
        atTop (𝓝 0) := by
      have hmaj : Tendsto (fun u : ℝ ↦ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * (Real.sqrt (2 * Real.pi))⁻¹)).mul hexp_lim
      refine squeeze_zero' ?_ ?_ hmaj
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact mul_nonneg (div_nonneg (by norm_num) (szarekWernerDen_pos (by linarith)).le)
          (gaussianPDFReal_nonneg 0 1 u)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        have hs2 : 2 ≤ Real.sqrt (u ^ 2 + 8) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hcoef : 4 / (3 * u + Real.sqrt (u ^ 2 + 8)) ≤ 2 :=
          (div_le_iff₀ (by linarith)).mpr (by linarith)
        rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.exp_nonneg _)
    simpa only [sub_zero] using hterm1.sub tendsto_gaussianQ_atTop
  have hx1 : max x 0 + 1 ∈ Set.Ioi (-1 : ℝ) := by simp; linarith [le_max_right x 0]
  have hlt1 : x < max x 0 + 1 := lt_of_le_of_lt (le_max_left x 0) (lt_add_one _)
  have hge0 : 0 ≤ D (max x 0 + 1) := by
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨max x 0 + 1, fun y hy ↦ ?_⟩)
    rcases eq_or_lt_of_le hy with rfl | hlt
    · exact le_rfl
    · exact (hanti hx1 (Set.mem_Ioi.mpr (lt_of_lt_of_le hx1 hy)) hlt).le
  exact hge0.trans_lt (hanti hx hx1 hlt1)

/-- **Szarek–Werner strict upper bound for the Gaussian tail**: for every $x > -1$,
$Q(x) < 4\phi(x) / (3x + \sqrt{x^2 + 8})$. -/
theorem gaussianQ_lt_szarekWerner {x : ℝ} (hx : -1 < x) :
    gaussianQ x < 4 * gaussianPDFReal 0 1 x / (3 * x + Real.sqrt (x ^ 2 + 8)) := by
  have h := sub_pos.mp (szarekWerner_diff_pos hx)
  rwa [div_mul_eq_mul_div] at h

/-- **Szarek–Werner upper bound for the Gaussian tail**: for every $x > -1$,
$Q(x) \le 4\phi(x) / (3x + \sqrt{x^2 + 8})$. -/
theorem gaussianQ_le_szarekWerner {x : ℝ} (hx : -1 < x) :
    gaussianQ x ≤ 4 * gaussianPDFReal 0 1 x / (3 * x + Real.sqrt (x ^ 2 + 8)) :=
  (gaussianQ_lt_szarekWerner hx).le

/-- **Szarek–Werner strict upper bound for Mills' ratio**: for every $x > -1$,
$R(x) < 4 / (3x + \sqrt{x^2 + 8})$. -/
theorem millsRatio_lt_szarekWerner {x : ℝ} (hx : -1 < x) :
    millsRatio x < 4 / (3 * x + Real.sqrt (x ^ 2 + 8)) := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [millsRatio_def, div_lt_iff₀ hφ, div_mul_eq_mul_div]
  exact gaussianQ_lt_szarekWerner hx

/-- **Szarek–Werner upper bound for Mills' ratio**: for every $x > -1$,
$R(x) \le 4 / (3x + \sqrt{x^2 + 8})$. -/
theorem millsRatio_le_szarekWerner {x : ℝ} (hx : -1 < x) :
    millsRatio x ≤ 4 / (3 * x + Real.sqrt (x ^ 2 + 8)) :=
  (millsRatio_lt_szarekWerner hx).le

/-- Domain sharpness of the Szarek–Werner Mills' ratio bound at $x = -2 < -1$. -/
theorem not_millsRatio_le_szarekWerner_neg_two :
    ¬ millsRatio (-2) ≤ 4 / (3 * (-2) + Real.sqrt ((-2 : ℝ) ^ 2 + 8)) := by
  have hs : Real.sqrt ((-2 : ℝ) ^ 2 + 8) < 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hneg : 4 / (3 * (-2) + Real.sqrt ((-2 : ℝ) ^ 2 + 8)) < 0 :=
    div_neg_of_pos_of_neg (by norm_num) (by linarith)
  exact not_le.mpr (hneg.trans (millsRatio_pos (-2)))

/-- Domain sharpness of the Szarek–Werner Gaussian tail bound at $x = -2 < -1$. -/
theorem not_gaussianQ_le_szarekWerner_neg_two :
    ¬ gaussianQ (-2) ≤
      4 * gaussianPDFReal 0 1 (-2) / (3 * (-2) + Real.sqrt ((-2 : ℝ) ^ 2 + 8)) := by
  have hs : Real.sqrt ((-2 : ℝ) ^ 2 + 8) < 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hneg : 4 * gaussianPDFReal 0 1 (-2) / (3 * (-2) + Real.sqrt ((-2 : ℝ) ^ 2 + 8)) < 0 :=
    div_neg_of_pos_of_neg (mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 (-2) one_ne_zero))
      (by linarith)
  exact not_le.mpr (hneg.trans (gaussianQ_pos (-2)))

/-! ### Inverse Mills ratio strict monotonicity -/

/-- Global strict monotonicity of $x \mapsto x\,R(x)$ on $\mathbb{R}$. -/
theorem strictMono_mul_millsRatio : StrictMono (fun x : ℝ ↦ x * millsRatio x) := by
  refine strictMono_of_hasDerivAt_pos
    (f' := fun x ↦ (x ^ 2 + 1) * millsRatio x - x) (fun x ↦ ?_) fun x ↦ ?_
  · exact ((hasDerivAt_id' x).fun_mul (hasDerivAt_millsRatio x)).congr_deriv (by ring)
  · have hlt := div_add_one_lt_millsRatio x
    have hpos : 0 < x ^ 2 + 1 := by positivity
    rw [div_lt_iff₀ hpos] at hlt
    linarith

/-- The reciprocal scaled Mills ratio $\phi(x) / (x\,Q(x)) = (x\,R(x))^{-1}$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_gaussianPDFReal_div_mul_gaussianQ :
    StrictAntiOn (fun x : ℝ ↦ gaussianPDFReal 0 1 x / (x * gaussianQ x)) (Set.Ioi 0) := by
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ),
      gaussianPDFReal 0 1 x / (x * gaussianQ x) = (x * millsRatio x)⁻¹ := fun x hx ↦ by
    have hx_ne : x ≠ 0 := hx.ne'
    have hφ_ne : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    field_simp [hx_ne, hφ_ne, (millsRatio_pos x).ne']
  intro x hx y hy hxy
  dsimp only
  rw [heq x hx, heq y hy]
  exact inv_strictAnti₀ (mul_pos hx (millsRatio_pos x)) (strictMono_mul_millsRatio hxy)

/-! ### Gaussian quantile-tail bridges -/

/-- At level $1 / 2$, the standard Gaussian quantile vanishes. -/
@[grind =]
theorem quantile_gaussianReal_zero_one_half : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Antisymmetry of the standard Gaussian quantile about $u = 1 / 2$:
$z(1 - u) = -z(u)$ for every $u \in (0, 1)$. -/
theorem quantile_gaussianReal_zero_one_one_sub {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu',
    TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    show 2 * (1 - u) - 1 = -(2 * u - 1) by ring, Real.erfInv_neg]
  ring

/-- Upper tail evaluated at the negated standard Gaussian quantile:
$Q(-z(u)) = u$ for every $u \in (0, 1)$. -/
theorem gaussianQ_neg_quantile_gaussianReal {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    gaussianQ (-((gaussianReal 0 1).quantile u)) = u := by
  have hy : 2 * u - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu, gaussianQ_eq_erfc_div_two,
    TauCeti.Real.erfc_def, neg_div, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos),
    TauCeti.Real.erf_neg, Real.erf_erfInv hy]
  ring

/-- Upper tail evaluated at the standard Gaussian quantile:
$Q(z(u)) = 1 - u$ for every $u \in (0, 1)$. -/
theorem gaussianQ_quantile_gaussianReal {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    gaussianQ ((gaussianReal 0 1).quantile u) = 1 - u := by
  have hy : 2 * u - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [gaussianQ_eq_erfc_div_two, TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    TauCeti.Real.erfc_def, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos),
    Real.erf_erfInv hy]
  ring

/-- Strict negativity of the standard Gaussian quantile on $(0, 1 / 2)$. -/
theorem quantile_gaussianReal_zero_one_lt_zero {u : ℝ} (hu : u ∈ Set.Ioo 0 (1 / 2)) :
    (gaussianReal 0 1).quantile u < 0 := by
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  have hy : 2 * u - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu01]
  have herf : Real.erfInv (2 * u - 1) < 0 := by
    rw [Real.erfInv_lt_iff hy, TauCeti.Real.erf_zero]
    linarith [hu.2]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) herf

end ProbabilityTheory

end
