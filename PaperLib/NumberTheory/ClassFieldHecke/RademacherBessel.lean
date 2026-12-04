module

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.NumberTheory.Farey.ModularHyperbola
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Bessel–Fourier Vertical Integrals and Incomplete Kloosterman Estimates for Rademacher Series

Analytic and arithmetic estimates supporting Rademacher's weight-$0$ circle-method expansion for
Faber polynomials in the modular $j$-invariant:

1. **Bessel–Fourier vertical-line integral**: exact evaluation of
   $\int_{-\infty}^{\infty} \exp\bigl(A (1 + i u) + B / (1 + i u)\bigr) (1 + i u)^{-2}\,du$
   via Fourier inversion on $\mathbb{R}$ and term-by-term integration:
   - equals $2\pi \sqrt{A / B}\, I_1(2\sqrt{A B})$ for $A > 0, B > 0$;
   - vanishes identically for $A \le 0, B > 0$.
2. **Incomplete Kloosterman completion bound**: for $c \ge 1$, $n \neq 0$, and any integer interval
   $[L, R]$ of length $\le c$, discrete Fourier completion combined with Estermann's composite
   Kloosterman bound gives
   $\bigl\Vert \sum_{x \in [L, R],\, (x, c) = 1} \psi_c(m x + n x^{-1}) \bigr\Vert
    \le (2 \log c + 4)\,\tau(c)\,\sqrt{|n|}\,\sqrt{c}$.
3. **Convergence and tail-sum bounds**: absolute summability of the weight-$0$ Rademacher series,
   uniform tail-integral bound $\int_{\max(0, N/c - 1)}^\infty (c^2(1 + u^2))^{-1}\,du \le 8/(cN)$,
   and vanishing of the averaged Kloosterman–divisor error sum
   $N^{-1} \sum_{c=1}^N (2 \log c + 4)\,\tau(c) / \sqrt{c} \to 0$.

## Main declarations

- `TauCeti.integral_Ioi_pow_div_factorial_mul_cexp_neg`
- `TauCeti.integral_cexp_mul_inv_one_add_I_pow`
- `TauCeti.integral_rademacher_pos_eq_besselI`
- `TauCeti.integral_rademacher_nonpos_eq_zero`
- `TauCeti.besselI_one_le`
- `TauCeti.norm_incompleteKloostermanSum_le`
- `TauCeti.summable_rademacherSubZero`
- `TauCeti.integral_Ioi_inv_sq_mul_one_add_sq_le`
- `TauCeti.tendsto_rademacher_error_sum`
-/

public section

open Complex Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators FourierTransform Nat

namespace TauCeti

/-! ### 1. Bessel–Fourier Vertical-Line Integrals -/

private lemma norm_one_add_I_mul (u : ℝ) :
    ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ = Real.sqrt (1 + u ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  ring_nf

private lemma one_add_I_mul_ne_zero (u : ℝ) : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma norm_one_add_I_mul_ge_one (u : ℝ) : 1 ≤ ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ := by
  rw [norm_one_add_I_mul]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg u])

private lemma norm_inv_one_add_I_mul_pow_le (k : ℕ) (u : ℝ) :
    ‖((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2)‖ ≤ (1 + u ^ 2)⁻¹ := by
  rw [norm_pow, norm_inv, pow_add, pow_two, ← mul_inv]
  have h1 : 1 ≤ ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ^ k :=
    one_le_pow₀ (norm_one_add_I_mul_ge_one u)
  have h2 : ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ * ‖(1 : ℂ) + Complex.I * (u : ℂ)‖ = 1 + u ^ 2 := by
    rw [norm_one_add_I_mul, Real.mul_self_sqrt (by positivity)]
  rw [h2, inv_pow]
  have hinv : (‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  calc (‖(1 : ℂ) + Complex.I * (u : ℂ)‖ ^ k)⁻¹ * (1 + u ^ 2)⁻¹
      ≤ 1 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (1 + u ^ 2)⁻¹ := one_mul _

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-a * t)) (Ioi 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hlim : Tendsto (fun t : ℝ ↦ (a / 2 * t) ^ m * Real.exp (-(a / 2 * t))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop ha2)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let R' : ℝ := max R 0
  have hcont : Continuous (fun t : ℝ ↦ t ^ m * Real.exp (-(a / 2) * t)) := by fun_prop
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R')).exists_bound_of_continuousOn
    hcont.continuousOn
  let M : ℝ := max (max M₀ 0) ((a / 2)⁻¹ ^ m)
  have hdom : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(a / 2) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 ha2).const_mul M
  refine hdom.mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ m * Real.exp (-a * t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_split : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases htR : t ≤ R'
  · have hbd := hM₀ t ⟨ht0, htR⟩
    rw [Real.norm_of_nonneg (by positivity)] at hbd
    exact hbd.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have htR' : R ≤ t := (le_max_left R 0).trans (le_of_not_ge htR)
    have hball := hR t htR'
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hball
    have hmul : t ^ m * Real.exp (-(a / 2) * t) =
        (a / 2)⁻¹ ^ m * ((a / 2 * t) ^ m * Real.exp (-(a / 2 * t))) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ ha2.ne', neg_mul]
    rw [hmul]
    calc (a / 2)⁻¹ ^ m * ((a / 2 * t) ^ m * Real.exp (-(a / 2 * t)))
        ≤ (a / 2)⁻¹ ^ m * 1 := mul_le_mul_of_nonneg_left hball.le (by positivity)
      _ = (a / 2)⁻¹ ^ m := mul_one _
      _ ≤ M := le_max_right _ _

private lemma tendsto_finset_sum_zero {ι α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Exact Laplace integral of a monomial: for $m \in \mathbb{N}$ and $\mathrm{Re}\,z > 0$,
$\int_0^\infty \frac{t^m}{m!} e^{-z t}\,dt = z^{-(m + 1)}$. -/
theorem integral_Ioi_pow_div_factorial_mul_cexp_neg (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ m / (m ! : ℂ)) * Complex.exp (-z * (t : ℂ))) =
      z⁻¹ ^ (m + 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  let F : ℝ → ℂ := fun t ↦
    -Complex.exp (-z * (t : ℂ)) *
      ∑ k ∈ Finset.range (m + 1), ((t : ℂ) ^ k / (k ! : ℂ)) * z⁻¹ ^ (m + 1 - k)
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (((t : ℂ) ^ m / (m ! : ℂ)) * Complex.exp (-z * (t : ℂ))) t := by
    intro t _
    have hexp : HasDerivAt (fun x : ℝ ↦ -Complex.exp (-z * (x : ℂ)))
        (z * Complex.exp (-z * (t : ℂ))) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      simpa [Pi.neg_def, mul_comm, mul_left_comm, mul_assoc] using h1.cexp.neg
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1), ((x : ℂ) ^ k / (k ! : ℂ)) * z⁻¹ ^ (m + 1 - k))
        (∑ k ∈ Finset.range (m + 1),
          (if k = 0 then (0 : ℂ) else ((t : ℂ) ^ (k - 1) / ((k - 1)! : ℂ)) * z⁻¹ ^ (m + 1 - k)))
        t := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      rcases k with _ | k
      · simpa using hasDerivAt_const t (z⁻¹ ^ (m + 1))
      · have hp : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).fun_pow (k + 1)
        refine ((hp.div_const ((k + 1)! : ℂ)).mul_const (z⁻¹ ^ (m + 1 - (k + 1)))).congr_deriv ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
          Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
    refine (hexp.mul hsum).congr_deriv ?_
    have htel :
        z * (∑ k ∈ Finset.range (m + 1), ((t : ℂ) ^ k / (k ! : ℂ)) * z⁻¹ ^ (m + 1 - k)) -
          ∑ k ∈ Finset.range (m + 1),
            (if k = 0 then (0 : ℂ) else ((t : ℂ) ^ (k - 1) / ((k - 1)! : ℂ)) * z⁻¹ ^ (m + 1 - k)) =
        (t : ℂ) ^ m / (m ! : ℂ) := by
      have h1 :
          z * (∑ k ∈ Finset.range (m + 1), ((t : ℂ) ^ k / (k ! : ℂ)) * z⁻¹ ^ (m + 1 - k)) =
            ∑ k ∈ Finset.range (m + 1), ((t : ℂ) ^ k / (k ! : ℂ)) * z⁻¹ ^ (m - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, pow_succ]
        field_simp [hz0]
      have h2 :
          (∑ k ∈ Finset.range (m + 1),
            (if k = 0 then (0 : ℂ)
             else ((t : ℂ) ^ (k - 1) / ((k - 1)! : ℂ)) * z⁻¹ ^ (m + 1 - k))) =
            ∑ k ∈ Finset.range m, ((t : ℂ) ^ k / (k ! : ℂ)) * z⁻¹ ^ (m - k) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show m + 1 - (k + 1) = m - k by omega]
      rw [h1, h2, Finset.sum_range_succ]
      simp
    linear_combination Complex.exp (-z * (t : ℂ)) * htel
  have hint : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) ^ m / (m ! : ℂ)) * Complex.exp (-z * (t : ℂ))) (Ioi 0) := by
    have hdom := integrableOn_pow_mul_exp_neg_mul_Ioi m hz
    refine (hdom.div_const (m ! : ℝ)).mono'
      (by fun_prop : Continuous fun t : ℝ ↦
        ((t : ℂ) ^ m / (m ! : ℂ)) * Complex.exp (-z * (t : ℂ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Complex.norm_exp,
      Complex.re_mul_ofReal, Complex.neg_re, Real.norm_of_nonneg ht.le]
    ring_nf; exact le_rfl
  have htend : Tendsto F atTop (𝓝 0) := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        Tendsto (fun t : ℝ ↦
          (-Complex.exp (-z * (t : ℂ))) * (((t : ℂ) ^ k / (k ! : ℂ)) * z⁻¹ ^ (m + 1 - k)))
          atTop (𝓝 0) := by
      intro k _
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop hz)
      have hconst : Tendsto (fun t : ℝ ↦
          ((z.re)⁻¹ ^ k / (k ! : ℝ) * ‖z⁻¹ ^ (m + 1 - k)‖) *
            ((z.re * t) ^ k * Real.exp (-(z.re * t)))) atTop (𝓝 0) := by
        simpa using hreal.const_mul ((z.re)⁻¹ ^ k / (k ! : ℝ) * ‖z⁻¹ ^ (m + 1 - k)‖)
      refine squeeze_zero_norm' ?_ hconst
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_neg, Complex.norm_exp,
        Complex.re_mul_ofReal, Complex.neg_re, norm_mul, norm_div, norm_pow, Complex.norm_real,
        Complex.norm_natCast, Real.norm_of_nonneg ht, mul_pow, ← neg_mul]
      have hinv : (z.re)⁻¹ ^ k * z.re ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hz.ne', one_pow]
      exact le_of_eq <| calc
        Real.exp (-z.re * t) * (t ^ k / (k ! : ℝ) * ‖z⁻¹ ^ (m + 1 - k)‖)
            = ((z.re)⁻¹ ^ k * z.re ^ k) *
              (Real.exp (-z.re * t) * (t ^ k / (k ! : ℝ) * ‖z⁻¹ ^ (m + 1 - k)‖)) := by
              rw [hinv, one_mul]
          _ = (z.re)⁻¹ ^ k / (k ! : ℝ) * ‖z⁻¹ ^ (m + 1 - k)‖ *
              (z.re ^ k * t ^ k * Real.exp (-z.re * t)) := by ring
    have hsum0 := tendsto_finset_sum_zero (Finset.range (m + 1)) hterm
    refine hsum0.congr fun t ↦ ?_
    simp only [F, Finset.mul_sum]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, zero_sub]
  simp only [F, Complex.ofReal_zero, mul_zero, neg_mul, neg_neg]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp

/-- Exact Fourier-inversion evaluation of
$\int_{-\infty}^\infty e^{A(1 + i u)} (1 + i u)^{-(k + 2)}\,du$ for $k \in \mathbb{N}$ and
$A \in \mathbb{R}$. -/
theorem integral_cexp_mul_inv_one_add_I_pow (k : ℕ) (A : ℝ) :
    (∫ u : ℝ, Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2)) =
      if 0 ≤ A then ((2 * Real.pi * (A ^ (k + 1) / ((k + 1)! : ℝ)) : ℝ) : ℂ) else 0 := by
  let f : ℝ → ℂ := fun t ↦
    if 0 ≤ t then (((t ^ (k + 1) / ((k + 1)! : ℝ)) * Real.exp (-t) : ℝ) : ℂ) else 0
  have hf_cont : Continuous f := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id
      fun t ht ↦ ?_
    subst ht
    simp [zero_pow (Nat.succ_ne_zero k)]
  have hf_int_Ioi : IntegrableOn
      (fun t : ℝ ↦ (((t ^ (k + 1) / ((k + 1)! : ℝ)) * Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
    have hr := integrableOn_pow_mul_exp_neg_mul_Ioi (k + 1) zero_lt_one
    have hr' : IntegrableOn
        (fun t : ℝ ↦ (t ^ (k + 1) / ((k + 1)! : ℝ)) * Real.exp (-t)) (Ioi 0) := by
      refine IntegrableOn.congr_fun (hr.div_const ((k + 1)! : ℝ)) (fun t _ ↦ ?_) measurableSet_Ioi
      simp only [neg_mul, one_mul]; ring
    exact hr'.ofReal
  have hf_int : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    refine ⟨?_, hf_int_Ioi.congr_fun (fun t ht ↦ by simp [f, ht.le]) measurableSet_Ioi⟩
    refine (integrableOn_zero (s := Iic (0 : ℝ))).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [f, zero_pow (Nat.succ_ne_zero k)]
    · simp [f, hlt.not_ge]
  have hFf : ∀ w : ℝ,
      (𝓕 f) w = ((1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I)⁻¹ ^ (k + 2) := by
    intro w
    rw [Real.fourier_eq]
    have hzero : ∫ t in Iic (0 : ℝ),
        Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp [f, zero_pow (Nat.succ_ne_zero k)]
      · simp [f, hlt.not_ge]
    have hsplit :
        (∫ t : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t) =
        (∫ t in Iic (0 : ℝ),
          Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t) +
        (∫ t in Ioi (0 : ℝ),
          Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t) := by
      have hint_all : Integrable fun t : ℝ ↦
          Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t := by
        refine hf_int.norm.mono'
          ((by fun_prop : Continuous _).aestronglyMeasurable.mul hf_cont.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ ?_)
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_zero, one_mul]
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hsmul : (∫ t : ℝ, 𝐞 (-inner ℝ t w) • f t) =
        ∫ t : ℝ, Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      push_cast; congr 2; ring
    rw [hsmul, hsplit, hzero, zero_add]
    have hIoi : (∫ t in Ioi (0 : ℝ),
        Complex.exp (-(2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * Complex.I)) * f t) =
        ∫ t in Ioi (0 : ℝ),
          ((t : ℂ) ^ (k + 1) / ((k + 1)! : ℂ)) *
            Complex.exp (-((1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I) * (t : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [f, ht.le, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [mul_comm, mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hIoi]
    have hzre : (0 : ℝ) < ((1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I).re := by
      simp [Complex.mul_re, Complex.mul_im]
    exact integral_Ioi_pow_div_factorial_mul_cexp_neg (k + 1) hzre
  have hFf_int : Integrable (𝓕 f) := by
    have hdom : Integrable (fun w : ℝ ↦ (1 + (2 * Real.pi * w) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hcont_Ff : Continuous (𝓕 f) := by
      rw [funext hFf]
      refine Continuous.pow (Continuous.inv₀ (by fun_prop) fun w ↦ ?_) (k + 2)
      have hne := one_add_I_mul_ne_zero (2 * Real.pi * w)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hne
    refine hdom.mono' hcont_Ff.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    rw [hFf]
    have heq : (1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I =
        (1 : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact norm_inv_one_add_I_mul_pow_le k (2 * Real.pi * w)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) A
  rw [Real.fourierInv_eq] at hinv
  have hinv' : (∫ w : ℝ, Complex.exp (2 * (Real.pi : ℂ) * (A : ℂ) * (w : ℂ) * Complex.I) *
      ((1 : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ))⁻¹ ^ (k + 2)) = f A := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [hFf, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    have h1 : (1 : ℂ) + Complex.I * (2 * (Real.pi : ℂ) * (w : ℂ)) =
        (1 : ℂ) + 2 * (Real.pi : ℂ) * (w : ℂ) * Complex.I := by ring
    rw [h1]; congr 2; ring
  have hscale :
      (∫ u : ℝ, Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2)) =
      (2 * (Real.pi : ℂ)) * f A := by
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2)) (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul] at hcomp
    have hrew : (∫ w : ℝ, Complex.exp ((A : ℂ) * (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ))) *
        ((1 : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ))⁻¹ ^ (k + 2)) = f A := by
      rw [← hinv']
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; push_cast; congr 2; ring
    rw [hrew] at hcomp
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    calc (∫ u : ℝ, Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
            ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2))
        = (2 * (Real.pi : ℂ)) * (((2 * Real.pi)⁻¹ : ℝ) *
            ∫ u : ℝ, Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
              ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2)) := by
          push_cast; field_simp [h2pi]
      _ = (2 * (Real.pi : ℂ)) * f A := by rw [← hcomp]
  have hfactor :
      (∫ u : ℝ, Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2)) =
      Complex.exp (A : ℂ) *
        ∫ u : ℝ, Complex.exp ((A : ℂ) * (Complex.I * (u : ℂ))) *
          ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (k + 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [mul_add, mul_one, Complex.exp_add, mul_assoc]
  rw [hfactor, hscale]
  by_cases hA : 0 ≤ A
  · simp only [f, hA, ↓reduceIte]
    have hexp : Complex.exp (A : ℂ) * Complex.exp (-(A : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    push_cast
    calc Complex.exp (A : ℂ) *
          (2 * (Real.pi : ℂ) * ((A : ℂ) ^ (k + 1) / ((k + 1)! : ℂ) * Complex.exp (-(A : ℂ))))
        = (Complex.exp (A : ℂ) * Complex.exp (-(A : ℂ))) *
          (2 * (Real.pi : ℂ) * ((A : ℂ) ^ (k + 1) / ((k + 1)! : ℂ))) := by ring
      _ = 2 * (Real.pi : ℂ) * ((A : ℂ) ^ (k + 1) / ((k + 1)! : ℂ)) := by rw [hexp, one_mul]
  · simp [f, hA]

private lemma rademacher_series_expansion (A B : ℝ) (u : ℝ) :
    HasSum
      (fun m : ℕ ↦ ((B ^ m / (m ! : ℝ) : ℝ) : ℂ) *
        (Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
          ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (m + 2)))
      (Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)) +
          (B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) /
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2) := by
  have hexp : HasSum
      (fun m : ℕ ↦ ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) ^ m / (m ! : ℂ))
      (Complex.exp ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ)))) := by
    simpa [Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ)))
  have hmul := hexp.mul_left (Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) /
      ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2)
  have hlim :
      Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) / ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2 *
          Complex.exp ((B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) =
        Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)) +
            (B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) /
          ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2 := by
    rw [Complex.exp_add]; ring
  rw [← hlim]
  refine hmul.congr_fun fun m ↦ ?_
  push_cast
  rw [div_pow, pow_add, inv_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_pow]
  ring

private lemma integral_rademacher_eq_tsum (A : ℝ) {B : ℝ} (hB : 0 < B) :
    (∫ u : ℝ, Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)) +
          (B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) /
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2) =
      ∑' m : ℕ, ((B ^ m / (m ! : ℝ) : ℝ) : ℂ) *
        (if 0 ≤ A then ((2 * Real.pi * (A ^ (m + 1) / ((m + 1)! : ℝ)) : ℝ) : ℂ) else 0) := by
  let F : ℕ → ℝ → ℂ := fun m u ↦
    ((B ^ m / (m ! : ℝ) : ℝ) : ℂ) *
      (Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ))) *
        ((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (m + 2))
  have hF_norm : ∀ m : ℕ, ∀ u : ℝ,
      ‖F m u‖ ≤ (B ^ m / (m ! : ℝ) * Real.exp A) * (1 + u ^ 2)⁻¹ := by
    intro m u
    simp only [F, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ B ^ m / (m ! : ℝ))]
    have hexp : ‖Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)))‖ = Real.exp A := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
    rw [hexp]
    have hpow := norm_inv_one_add_I_mul_pow_le m u
    calc B ^ m / (m ! : ℝ) * (Real.exp A * ‖((1 : ℂ) + Complex.I * (u : ℂ))⁻¹ ^ (m + 2)‖)
        ≤ B ^ m / (m ! : ℝ) * (Real.exp A * (1 + u ^ 2)⁻¹) := by gcongr
      _ = (B ^ m / (m ! : ℝ) * Real.exp A) * (1 + u ^ 2)⁻¹ := by ring
  have hF_cont : ∀ m : ℕ, Continuous (F m) := fun m ↦ by
    refine Continuous.mul continuous_const (Continuous.mul (by fun_prop) ?_)
    exact (Continuous.inv₀ (by fun_prop) one_add_I_mul_ne_zero).pow (m + 2)
  have hF_int : ∀ m : ℕ, Integrable (F m) := fun m ↦
    (integrable_inv_one_add_sq.const_mul (B ^ m / (m ! : ℝ) * Real.exp A)).mono'
      (hF_cont m).aestronglyMeasurable (Eventually.of_forall (hF_norm m))
  have hF_sum : Summable fun m : ℕ ↦ ∫ u : ℝ, ‖F m u‖ := by
    have hbound_sum : Summable fun m : ℕ ↦
        (B ^ m / (m ! : ℝ) * Real.exp A) * ∫ u : ℝ, (1 + u ^ 2)⁻¹ := by
      have hexpB : Summable fun m : ℕ ↦ B ^ m / (m ! : ℝ) :=
        (NormedSpace.expSeries_div_hasSum_exp B).summable
      exact (hexpB.mul_right (Real.exp A)).mul_right (∫ u : ℝ, (1 + u ^ 2)⁻¹)
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      hbound_sum
    calc ∫ u : ℝ, ‖F m u‖
        ≤ ∫ u : ℝ, (B ^ m / (m ! : ℝ) * Real.exp A) * (1 + u ^ 2)⁻¹ :=
          integral_mono (hF_int m).norm (integrable_inv_one_add_sq.const_mul _) (hF_norm m)
      _ = (B ^ m / (m ! : ℝ) * Real.exp A) * ∫ u : ℝ, (1 + u ^ 2)⁻¹ := integral_const_mul _ _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : (fun u : ℝ ↦ ∑' m : ℕ, F m u) = fun u : ℝ ↦
      Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)) +
        (B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) /
      ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2 :=
    funext fun u ↦ (rademacher_series_expansion A B u).tsum_eq
  rw [← hpt, ← hswap]
  refine tsum_congr fun m ↦ ?_
  simp only [F, MeasureTheory.integral_const_mul, integral_cexp_mul_inv_one_add_I_pow]

/-- **Bessel–Fourier vertical-line integral (positive exponent)**: for $A > 0$ and $B > 0$,
$\int_{-\infty}^\infty \exp\bigl(A(1 + i u) + B / (1 + i u)\bigr) (1 + i u)^{-2}\,du
  = 2\pi \sqrt{A / B}\, I_1(2\sqrt{A B})$. -/
theorem integral_rademacher_pos_eq_besselI {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ u : ℝ, Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)) +
          (B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) /
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2) =
      ((2 * Real.pi * Real.sqrt (A / B) * Real.besselI 1 (2 * Real.sqrt (A * B)) : ℝ) : ℂ) := by
  rw [integral_rademacher_eq_tsum A hB]
  have hbes := (Real.hasSum_besselI_natCast 1 (2 * Real.sqrt (A * B))).mul_left
    (2 * Real.pi * Real.sqrt (A / B))
  have hC := Complex.hasSum_ofReal.mpr hbes
  simp only [Nat.cast_one] at hC
  rw [← hC.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [ite_eq_left hA.le, ← Complex.ofReal_mul]
  congr 1
  have hsq : Real.sqrt (A * B) ^ 2 = A * B := Real.sq_sqrt (by positivity)
  have h2m : (2 * Real.sqrt (A * B) / 2) ^ (2 * m + 1) =
      Real.sqrt (A * B) * (A * B) ^ m := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, pow_succ, pow_mul, hsq, mul_comm]
  have hsqrt : Real.sqrt (A / B) * Real.sqrt (A * B) = A := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ A / B),
      show A / B * (A * B) = A ^ 2 by field_simp [hB.ne'], Real.sqrt_sq hA.le]
  rw [h2m, mul_pow]
  calc B ^ m / (m ! : ℝ) * (2 * Real.pi * (A ^ (m + 1) / ((m + 1)! : ℝ)))
      = 2 * Real.pi * A * (A ^ m * B ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))) := by
        rw [pow_succ]; ring
    _ = 2 * Real.pi * (Real.sqrt (A / B) * Real.sqrt (A * B)) *
        (A ^ m * B ^ m / ((m ! : ℝ) * ((m + 1)! : ℝ))) := by
        rw [hsqrt]
    _ = 2 * Real.pi * Real.sqrt (A / B) *
        (Real.sqrt (A * B) * (A ^ m * B ^ m) / ((m ! : ℝ) * ((m + 1)! : ℝ))) := by
        ring

/-- **Bessel–Fourier vertical-line integral (nonpositive exponent)**: for $A \le 0$ and $B > 0$,
$\int_{-\infty}^\infty \exp\bigl(A(1 + i u) + B / (1 + i u)\bigr) (1 + i u)^{-2}\,du = 0$. -/
theorem integral_rademacher_nonpos_eq_zero {A B : ℝ} (hA : A ≤ 0) (hB : 0 < B) :
    (∫ u : ℝ, Complex.exp ((A : ℂ) * (1 + Complex.I * (u : ℂ)) +
          (B : ℂ) / ((1 : ℂ) + Complex.I * (u : ℂ))) /
        ((1 : ℂ) + Complex.I * (u : ℂ)) ^ 2) = 0 := by
  rw [integral_rademacher_eq_tsum A hB]
  rcases eq_or_lt_of_le hA with rfl | hlt
  · simp [zero_pow (Nat.succ_ne_zero _)]
  · simp [hlt.not_ge]

/-- Elementary upper bound $0 \le I_1(x) \le \frac{x}{2} e^{x^2 / 4}$ for $x \ge 0$. -/
theorem besselI_one_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.besselI 1 x ∧ Real.besselI 1 x ≤ (x / 2) * Real.exp (x ^ 2 / 4) := by
  have hsum := Real.hasSum_besselI_natCast 1 x
  simp only [Nat.cast_one] at hsum
  have hexp : HasSum (fun j : ℕ ↦ (x / 2) * ((x ^ 2 / 4) ^ j / (j ! : ℝ)))
      ((x / 2) * Real.exp (x ^ 2 / 4)) := by
    have h0 : HasSum (fun j : ℕ ↦ (x ^ 2 / 4) ^ j / (j ! : ℝ)) (Real.exp (x ^ 2 / 4)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 4)
    exact h0.mul_left (x / 2)
  have hnonneg : ∀ j : ℕ, 0 ≤ (x / 2) ^ (2 * j + 1) / ((j ! : ℝ) * ((j + 1)! : ℝ)) :=
    fun j ↦ by positivity
  refine ⟨hsum.nonneg hnonneg, hasSum_le (fun j ↦ ?_) hsum hexp⟩
  have h1 : (1 : ℝ) ≤ ((j + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
  have hpow : (x / 2) ^ (2 * j + 1) = (x / 2) * (x ^ 2 / 4) ^ j := by
    rw [pow_succ, pow_mul, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm]
  rw [hpow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) j !])

/-! ### 2. Incomplete Kloosterman Completion Bound -/

private lemma zmod_indicator_eq_sum_stdExpChar {c : ℕ} [NeZero c] (x : ℤ) (u : (ZMod c)ˣ) :
    (if (x : ZMod c) = (u : ZMod c) then (1 : ℂ) else 0) =
      ((c : ℂ))⁻¹ * ∑ a : ZMod c,
        ZMod.stdExpChar c (-(a * (x : ZMod c))) * ZMod.stdExpChar c (a * (u : ZMod c)) := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have horth := ZMod.sum_stdExpChar_mul c ((u : ZMod c) - (x : ZMod c))
  have hrew : (∑ a : ZMod c,
        ZMod.stdExpChar c (-(a * (x : ZMod c))) * ZMod.stdExpChar c (a * (u : ZMod c))) =
      ∑ a : ZMod c, ZMod.stdExpChar c (((u : ZMod c) - (x : ZMod c)) * a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← ZMod.stdExpChar_add]
    congr 1; ring
  rw [hrew, horth]
  by_cases h : (x : ZMod c) = (u : ZMod c)
  · simp [h, hc0]
  · have hsub : (u : ZMod c) - (x : ZMod c) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-- **Incomplete Kloosterman completion bound**: for $c \ge 1$, $m, n \in \mathbb{Z}$ with
$n \neq 0$, and an integer interval $[L, R]$ of length $R - L < c$,
$\bigl\Vert \sum_{x \in [L, R],\, x \equiv u \in (\mathbb{Z}/c\mathbb{Z})^\times}
  \psi_c(m u + n u^{-1}) \bigr\Vert \le (2 \log c + 4)\,\tau(c)\,\sqrt{|n|}\,\sqrt{c}$. -/
theorem norm_incompleteKloostermanSum_le {c : ℕ} [NeZero c] {m n : ℤ} (hn : n ≠ 0)
    {L R : ℤ} (hLR : R - L < (c : ℤ)) :
    ‖∑ x ∈ Finset.Icc L R, ∑ u : (ZMod c)ˣ,
        if (x : ZMod c) = (u : ZMod c) then
          ZMod.stdExpChar c ((m : ZMod c) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹)
        else 0‖ ≤
      (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) *
        Real.sqrt (n.natAbs : ℝ) * Real.sqrt (c : ℝ) := by
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
  have hrew :
      (∑ x ∈ Finset.Icc L R, ∑ u : (ZMod c)ˣ,
        if (x : ZMod c) = (u : ZMod c) then
          ZMod.stdExpChar c ((m : ZMod c) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹)
        else 0) =
      ((c : ℂ))⁻¹ * ∑ a : ZMod c,
        (∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))) *
          Int.kloostermanSum (m + (a.val : ℤ)) n c := by
    have hstep1 :
        (∑ x ∈ Finset.Icc L R, ∑ u : (ZMod c)ˣ,
          if (x : ZMod c) = (u : ZMod c) then
            ZMod.stdExpChar c ((m : ZMod c) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹)
          else 0) =
        ∑ x ∈ Finset.Icc L R, ∑ u : (ZMod c)ˣ,
          ((c : ℂ))⁻¹ * ∑ a : ZMod c,
            ZMod.stdExpChar c (-(a * (x : ZMod c))) *
              ZMod.stdExpChar c
                (((m : ZMod c) + a) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      have hite :
          (if (x : ZMod c) = (u : ZMod c) then
            ZMod.stdExpChar c ((m : ZMod c) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹)
           else 0) =
          (if (x : ZMod c) = (u : ZMod c) then (1 : ℂ) else 0) *
            ZMod.stdExpChar c ((m : ZMod c) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹) := by
        split_ifs <;> ring
      rw [hite, zmod_indicator_eq_sum_stdExpChar x u, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_assoc, ← ZMod.stdExpChar_add]
      congr 2; ring
    rw [hstep1]
    simp_rw [← Finset.mul_sum]
    congr 1
    calc ∑ x ∈ Finset.Icc L R, ∑ u : (ZMod c)ˣ, ∑ a : ZMod c,
            ZMod.stdExpChar c (-(a * (x : ZMod c))) *
              ZMod.stdExpChar c (((m : ZMod c) + a) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹)
        = ∑ x ∈ Finset.Icc L R, ∑ a : ZMod c, ∑ u : (ZMod c)ˣ,
            ZMod.stdExpChar c (-(a * (x : ZMod c))) *
              ZMod.stdExpChar c (((m : ZMod c) + a) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ZMod c, ∑ x ∈ Finset.Icc L R, ∑ u : (ZMod c)ˣ,
            ZMod.stdExpChar c (-(a * (x : ZMod c))) *
              ZMod.stdExpChar c (((m : ZMod c) + a) * (u : ZMod c) + (n : ZMod c) * ↑u⁻¹) :=
          Finset.sum_comm
      _ = ∑ a : ZMod c,
            (∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))) *
              Int.kloostermanSum (m + (a.val : ℤ)) n c := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Int.kloostermanSum_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
  have hK : ∀ a : ZMod c,
      ‖Int.kloostermanSum (m + (a.val : ℤ)) n c‖ ≤
        (c.divisors.card : ℝ) * Real.sqrt (n.natAbs : ℝ) * Real.sqrt (c : ℝ) := by
    intro a
    refine (Int.norm_kloostermanSum_le_card_divisors hc1 (m + (a.val : ℤ)) n).trans ?_
    have hgcd_le : Nat.gcd (Int.gcd (m + (a.val : ℤ)) n) c ≤ n.natAbs := by
      have hn_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
      have h1 : Int.gcd (m + (a.val : ℤ)) n ≤ n.natAbs :=
        Nat.gcd_le_right _ hn_pos
      have h2 : Nat.gcd (Int.gcd (m + (a.val : ℤ)) n) c ≤ Int.gcd (m + (a.val : ℤ)) n :=
        Nat.gcd_le_left c (Nat.gcd_pos_of_pos_right _ hn_pos)
      exact h2.trans h1
    gcongr
  have htri :
      ‖∑ a : ZMod c,
          (∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))) *
            Int.kloostermanSum (m + (a.val : ℤ)) n c‖ ≤
      (∑ a : ZMod c, ‖∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))‖) *
        ((c.divisors.card : ℝ) * Real.sqrt (n.natAbs : ℝ) * Real.sqrt (c : ℝ)) := by
    calc ‖∑ a : ZMod c,
            (∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))) *
              Int.kloostermanSum (m + (a.val : ℤ)) n c‖
        ≤ ∑ a : ZMod c,
            ‖(∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))) *
              Int.kloostermanSum (m + (a.val : ℤ)) n c‖ := norm_sum_le _ _
      _ ≤ ∑ a : ZMod c,
            ‖∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))‖ *
              ((c.divisors.card : ℝ) * Real.sqrt (n.natAbs : ℝ) * Real.sqrt (c : ℝ)) :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK a) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hsum_a :
      (∑ a : ZMod c, ‖∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))‖) ≤
        (c : ℝ) * (2 * Real.log (c : ℝ) + 4) := by
    have hbij :
        (∑ a : ZMod c, ‖∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))‖) =
          ∑ k ∈ Finset.range c,
            ‖∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-((k : ZMod c) * (x : ZMod c)))‖ := by
      refine (Finset.sum_nbij (fun k : ℕ ↦ (k : ZMod c)) (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun a _ ↦ ?_) (fun _ _ ↦ rfl)).symm
      · rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
      · exact ⟨a.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt a)),
          ZMod.natCast_zmod_val a⟩
    rw [hbij]
    have hsplit : Finset.range c = insert 0 (Finset.Icc 1 (c - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hzero : ‖∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(((0 : ℕ) : ZMod c) * (x : ZMod c)))‖ ≤
        (c : ℝ) := by
      simp only [Nat.cast_zero, zero_mul, neg_zero, ZMod.stdExpChar_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, Complex.norm_natCast]
      have hcard : (Finset.Icc L R).card ≤ c := by
        rw [Int.card_Icc]; omega
      exact_mod_cast hcard
    have hpos_sum :
        (∑ k ∈ Finset.Icc 1 (c - 1),
          ‖∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-((k : ZMod c) * (x : ZMod c)))‖) ≤
        ∑ k ∈ Finset.Icc 1 (c - 1), (Real.expSumCap (c : ℝ) ((k : ℝ) / (c : ℝ)) + 1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have heq_std :
          (∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-((k : ZMod c) * (x : ZMod c)))) =
          ∑ x ∈ Finset.Icc ⌈(L : ℝ)⌉ ⌊(R : ℝ)⌋,
            CircleMethod.stdExp (((-(k : ℤ) : ℤ) : ℝ) * (x : ℝ) / (c : ℝ)) := by
        rw [Int.ceil_intCast, Int.floor_intCast]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hcast : -((k : ZMod c) * (x : ZMod c)) = (((-(k : ℤ) * x : ℤ)) : ZMod c) := by
          push_cast; ring
        rw [hcast, ZMod.stdExpChar_intCast]
        congr 1; push_cast; ring
      rw [heq_std]
      have hsub : (R : ℝ) - (L : ℝ) ≤ (c : ℝ) := by exact_mod_cast hLR.le
      have hbd := CircleMethod.norm_sum_Icc_ceil_floor_stdExp_div_le hc1 hsub (-(k : ℤ))
      have hcap_neg : Real.expSumCap (c : ℝ) (((-(k : ℤ) : ℤ) : ℝ) / (c : ℝ)) =
          Real.expSumCap (c : ℝ) ((k : ℝ) / (c : ℝ)) := by
        push_cast; rw [neg_div, Real.expSumCap_neg_right]
      rwa [hcap_neg] at hbd
    have hcap_sum :
        (∑ k ∈ Finset.Icc 1 (c - 1), (Real.expSumCap (c : ℝ) ((k : ℝ) / (c : ℝ)) + 1)) ≤
          2 * (c : ℝ) * (Real.log (c : ℝ) + 1) + (c : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have h1 := Real.sum_Icc_expSumCap_div_le (Y := (c : ℝ)) hc1
      have h2 : (((c - 1 + 1 - 1 : ℕ) : ℝ)) ≤ (c : ℝ) := by
        exact_mod_cast (by omega : c - 1 + 1 - 1 ≤ c)
      linarith
    linarith
  calc (c : ℝ)⁻¹ * ‖∑ a : ZMod c,
          (∑ x ∈ Finset.Icc L R, ZMod.stdExpChar c (-(a * (x : ZMod c)))) *
            Int.kloostermanSum (m + (a.val : ℤ)) n c‖
      ≤ (c : ℝ)⁻¹ * ((c : ℝ) * (2 * Real.log (c : ℝ) + 4) *
          ((c.divisors.card : ℝ) * Real.sqrt (n.natAbs : ℝ) * Real.sqrt (c : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (htri.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hsum_a (by positivity)
    _ = (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) *
          Real.sqrt (n.natAbs : ℝ) * Real.sqrt (c : ℝ) := by
        field_simp [hcR.ne']

/-! ### 3. Summability, Tail-Integral Bound, and Averaged Error Decay -/

/-- Absolute summability of the weight-$0$ Rademacher Kloosterman–Bessel series for $d, n \ge 1$. -/
theorem summable_rademacherSubZero {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Summable fun c : ℕ ↦
      ((2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
        (Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
        (Real.besselI 1 (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ) := by
  let Cdiv := Nat.divisorRpowBoundConst (1 / 4)
  have hCdiv : 0 < Cdiv := Nat.divisorRpowBoundConst_pos (by norm_num)
  let M : ℝ :=
    (2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ))) *
      (Cdiv * Real.sqrt (n : ℝ)) *
      (2 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) *
        Real.exp ((4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ)) ^ 2 / 4))
  have hbase : Summable fun c : ℕ ↦ M * (((c + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
    have h1 : Summable fun m : ℕ ↦ (((m : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    exact (h1.comp_injective Nat.succ_injective).mul_left M
  refine Summable.of_norm_bounded hbase fun c ↦ ?_
  have hc_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos c)
  have h1c : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos c
  have hX_nn : 0 ≤ 4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) := by positivity
  have hX_le : 4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ≤
      4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) :=
    div_le_self (by positivity) h1c
  have hI1 := besselI_one_le hX_nn
  have hI1_bd :
      ‖(Real.besselI 1 (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)‖ ≤
        (2 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) *
          Real.exp ((4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ)) ^ 2 / 4)) /
        ((c + 1 : ℕ) : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hI1.1]
    refine hI1.2.trans ?_
    have hexp : Real.exp ((4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) ^ 2 / 4) ≤
        Real.exp ((4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ)) ^ 2 / 4) := by
      gcongr
    have hhalf : 4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) / 2 =
        2 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) := by ring
    rw [hhalf, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hc_pos.le
  have hK_bd :
      ‖Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)‖ ≤
        (Cdiv * Real.sqrt (n : ℝ)) * (((c + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [norm_div, Complex.norm_natCast]
    have hK := Int.norm_kloostermanSum_le_card_divisors (Nat.succ_pos c) (-(d : ℤ)) (n : ℤ)
    have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num : (0 : ℝ) < 1 / 4)
      (c + 1)
    have hgcd : Nat.gcd (Int.gcd (-(d : ℤ)) (n : ℤ)) (c + 1) ≤ n := by
      have h1 : Int.gcd (-(d : ℤ)) (n : ℤ) ≤ n := by
        simpa [Int.gcd_def] using Nat.gcd_le_right d (by omega : 0 < n)
      have h2 : Nat.gcd (Int.gcd (-(d : ℤ)) (n : ℤ)) (c + 1) ≤ Int.gcd (-(d : ℤ)) (n : ℤ) :=
        Nat.gcd_le_left (c + 1) (Nat.gcd_pos_of_pos_right _ (by omega : 0 < n))
      exact h2.trans h1
    have hsqrt_gcd : Real.sqrt (Nat.gcd (Int.gcd (-(d : ℤ)) (n : ℤ)) (c + 1) : ℝ) ≤
        Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hgcd)
    have hnum : ‖Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1)‖ ≤
        Cdiv * ((c + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) *
          Real.sqrt ((c + 1 : ℕ) : ℝ) := by
      refine hK.trans ?_
      gcongr
    refine (div_le_div_of_nonneg_right hnum hc_pos.le).trans_eq ?_
    have hpow : (((c + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ((c + 1 : ℕ) : ℝ)) /
        ((c + 1 : ℕ) : ℝ) = ((c + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc_pos]
      nth_rw 2 [← Real.rpow_one ((c + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_sub hc_pos]
      congr 1; norm_num
    calc Cdiv * ((c + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) *
            Real.sqrt ((c + 1 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)
        = (Cdiv * Real.sqrt (n : ℝ)) *
          ((((c + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ((c + 1 : ℕ) : ℝ)) /
            ((c + 1 : ℕ) : ℝ)) := by ring
      _ = (Cdiv * Real.sqrt (n : ℝ)) * ((c + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hpow]
  rw [norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)))]
  have hcombine :
      (((c + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) / ((c + 1 : ℕ) : ℝ) =
        (((c + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hc_pos.le]
    nth_rw 2 [← Real.rpow_one ((c + 1 : ℕ) : ℝ)]
    rw [← Real.rpow_sub hc_pos]
    congr 1; norm_num
  calc 2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) *
        ‖Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)‖ *
        ‖(Real.besselI 1 (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)‖
      ≤ 2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) *
          ((Cdiv * Real.sqrt (n : ℝ)) * ((c + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) *
          ((2 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) *
            Real.exp ((4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ)) ^ 2 / 4)) /
          ((c + 1 : ℕ) : ℝ)) := by gcongr
    _ = M * ((((c + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) / ((c + 1 : ℕ) : ℝ)) := by
          simp only [M]; ring
    _ = M * (((c + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [hcombine]

/-- Uniform upper bound $\int_{\max(0, N/c - 1)}^\infty \frac{du}{c^2 (1 + u^2)} \le \frac{8}{c N}$
valid for all $1 \le c \le N$. -/
theorem integral_Ioi_inv_sq_mul_one_add_sq_le {c N : ℕ} (hc : 1 ≤ c) (hcN : c ≤ N) :
    (∫ u in Ioi (max (0 : ℝ) ((N : ℝ) / (c : ℝ) - 1)),
        ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) ≤ 8 / ((c : ℝ) * (N : ℝ)) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hc.trans hcN)
  have hfactor : (∫ u in Ioi (max (0 : ℝ) ((N : ℝ) / (c : ℝ) - 1)),
        ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) =
      ((c : ℝ) ^ 2)⁻¹ * ∫ u in Ioi (max (0 : ℝ) ((N : ℝ) / (c : ℝ) - 1)), (1 + u ^ 2)⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_inv _ _
  rw [hfactor]
  by_cases h2c : 2 * c ≤ N
  · have h2cR : 2 * (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2c
    have hlow : (N : ℝ) / (2 * (c : ℝ)) ≤ max (0 : ℝ) ((N : ℝ) / (c : ℝ) - 1) := by
      refine le_max_of_le_right ?_
      rw [le_sub_iff_add_le, le_div_iff₀ hcR]
      have hmul : ((N : ℝ) / (2 * (c : ℝ)) + 1) * (c : ℝ) = (N : ℝ) / 2 + (c : ℝ) := by
        field_simp [hcR.ne']
      linarith
    have hpos_low : 0 < (N : ℝ) / (2 * (c : ℝ)) := by positivity
    have hmono1 :
        (∫ u in Ioi (max (0 : ℝ) ((N : ℝ) / (c : ℝ) - 1)), (1 + u ^ 2)⁻¹) ≤
          ∫ u in Ioi ((N : ℝ) / (2 * (c : ℝ))), (1 + u ^ 2)⁻¹ :=
      setIntegral_mono_set integrable_inv_one_add_sq.integrableOn
        (Eventually.of_forall fun u ↦ by positivity)
        (Eventually.of_forall fun u hu ↦ lt_of_le_of_lt hlow hu)
    have hint_invsq : IntegrableOn (fun u : ℝ ↦ u ^ (-(2 : ℝ))) (Ioi ((N : ℝ) / (2 * (c : ℝ)))) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hpos_low
    have hmono2 :
        (∫ u in Ioi ((N : ℝ) / (2 * (c : ℝ))), (1 + u ^ 2)⁻¹) ≤
          ∫ u in Ioi ((N : ℝ) / (2 * (c : ℝ))), u ^ (-(2 : ℝ)) := by
      refine setIntegral_mono_on integrable_inv_one_add_sq.integrableOn hint_invsq
        measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hpos_low.trans hu
      rw [Real.rpow_neg hu_pos.le, show (u : ℝ) ^ (2 : ℝ) = u ^ 2 by norm_cast]
      exact inv_anti₀ (sq_pos_of_pos hu_pos) (by linarith)
    have heval : (∫ u in Ioi ((N : ℝ) / (2 * (c : ℝ))), u ^ (-(2 : ℝ))) =
        2 * (c : ℝ) / (N : ℝ) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hpos_low]
      rw [show -(2 : ℝ) + 1 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
      field_simp [hcR.ne', hNR.ne']
    calc ((c : ℝ) ^ 2)⁻¹ * ∫ u in Ioi (max (0 : ℝ) ((N : ℝ) / (c : ℝ) - 1)), (1 + u ^ 2)⁻¹
        ≤ ((c : ℝ) ^ 2)⁻¹ * (2 * (c : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left ((hmono1.trans hmono2).trans_eq heval) (by positivity)
      _ = 2 / ((c : ℝ) * (N : ℝ)) := by field_simp [hcR.ne', hNR.ne']
      _ ≤ 8 / ((c : ℝ) * (N : ℝ)) := by gcongr; norm_num
  · have hlt : (N : ℝ) < 2 * (c : ℝ) := by exact_mod_cast (by omega : N < 2 * c)
    have hmono :
        (∫ u in Ioi (max (0 : ℝ) ((N : ℝ) / (c : ℝ) - 1)), (1 + u ^ 2)⁻¹) ≤
          ∫ u : ℝ, (1 + u ^ 2)⁻¹ :=
      setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun u ↦ by positivity)
    have hpi : (∫ u : ℝ, (1 + u ^ 2)⁻¹) = Real.pi := integral_univ_inv_one_add_sq
    have hstep : ((c : ℝ) ^ 2)⁻¹ * Real.pi ≤ 8 / ((c : ℝ) * (N : ℝ)) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos hcR) (mul_pos hcR hNR)]
      have hpi_le : Real.pi * (N : ℝ) ≤ 8 * (c : ℝ) := by
        nlinarith [Real.pi_lt_four, hcR, hNR]
      calc Real.pi * ((c : ℝ) * (N : ℝ)) = (Real.pi * (N : ℝ)) * (c : ℝ) := by ring
        _ ≤ (8 * (c : ℝ)) * (c : ℝ) := mul_le_mul_of_nonneg_right hpi_le hcR.le
        _ = 8 * (c : ℝ) ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left (hmono.trans_eq hpi) (by positivity)).trans hstep

/-- Decay of the averaged Kloosterman–divisor error sum:
$N^{-1} \sum_{c = 1}^{N} (2 \log c + 4)\,\tau(c) / \sqrt{c} \to 0$ as $N \to \infty$. -/
theorem tendsto_rademacher_error_sum :
    Tendsto
      (fun N : ℕ ↦
        ((N : ℝ))⁻¹ * ∑ c ∈ Finset.Icc 1 N,
          (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ))
      atTop (𝓝 0) := by
  let Cdiv := Nat.divisorRpowBoundConst (1 / 8)
  have hCdiv : 0 < Cdiv := Nat.divisorRpowBoundConst_pos (by norm_num)
  have hterm_le : ∀ c : ℕ, 1 ≤ c →
      (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ) ≤
        (20 * Cdiv) * (c : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro c hc
    have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hcpos : (0 : ℝ) < (c : ℝ) := by linarith
    have hc18 : (1 : ℝ) ≤ (c : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hcR (by norm_num)
    have hlog : Real.log (c : ℝ) ≤ 8 * (c : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hcpos (1 / 8 : ℝ))
      rw [Real.log_rpow hcpos] at h1
      linarith
    have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
      (by norm_num : (0 : ℝ) < 1 / 8) c
    have hnum : (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) ≤
        20 * Cdiv * (c : ℝ) ^ (1 / 4 : ℝ) := by
      have hlin : 2 * Real.log (c : ℝ) + 4 ≤ 20 * (c : ℝ) ^ (1 / 8 : ℝ) := by linarith
      calc (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ)
          ≤ (20 * (c : ℝ) ^ (1 / 8 : ℝ)) * (Cdiv * (c : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul hlin htau (Nat.cast_nonneg _) (by positivity)
        _ = 20 * Cdiv * ((c : ℝ) ^ (1 / 8 : ℝ) * (c : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ = 20 * Cdiv * (c : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hcpos]; congr 2; norm_num
    refine (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hcpos]
    congr 2; norm_num
  have hupper : Tendsto (fun N : ℕ ↦
      (20 * Cdiv) * (((N : ℝ) ^ (-(1 / 2 : ℝ))) + ((N : ℝ) ^ (-(1 / 8 : ℝ))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    simpa using (h1.add h2).const_mul (20 * Cdiv)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 1] with N _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c hc ↦ ?_)
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
    have hlog0 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set K : ℕ := Nat.sqrt N
    have hK_le : K ≤ N := Nat.sqrt_le_self N
    have hKR_le : (K : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg K) hNR.le, sq]
      exact_mod_cast Nat.sqrt_le N
    have hsum_split :
        (∑ c ∈ Finset.Icc 1 N, (c : ℝ) ^ (-(1 / 4 : ℝ))) ≤
          Real.sqrt (N : ℝ) + (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
      have hpart : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        rw [Finset.mem_Icc] at hc1 hc2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hleft : ∑ c ∈ Finset.Icc 1 K, (c : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        calc ∑ c ∈ Finset.Icc 1 K, (c : ℝ) ^ (-(1 / 4 : ℝ))
            ≤ ∑ _c ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun c hc ↦
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Finset.mem_Icc.mp hc).1)
                (by norm_num)
          _ = (K : ℝ) := by simp
          _ ≤ Real.sqrt (N : ℝ) := hKR_le
      have hright : ∑ c ∈ Finset.Icc (K + 1) N, (c : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
        have hK1_ge : Real.sqrt (N : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_left (by positivity), sq]
          exact_mod_cast (Nat.lt_succ_sqrt N).le
        calc ∑ c ∈ Finset.Icc (K + 1) N, (c : ℝ) ^ (-(1 / 4 : ℝ))
            ≤ ∑ _c ∈ Finset.Icc (K + 1) N, (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              have hcK : Real.sqrt (N : ℝ) ≤ (c : ℝ) :=
                hK1_ge.trans (by exact_mod_cast (Finset.mem_Icc.mp hc).1)
              calc (c : ℝ) ^ (-(1 / 4 : ℝ))
                  ≤ (Real.sqrt (N : ℝ)) ^ (-(1 / 4 : ℝ)) :=
                    Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hNR) hcK (by norm_num)
                _ = (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNR.le]; congr 1; norm_num
          _ = ((Finset.Icc (K + 1) N).card : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - (K + 1) ≤ N)
      linarith
    calc ((N : ℝ))⁻¹ * ∑ c ∈ Finset.Icc 1 N,
            (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ)
        ≤ ((N : ℝ))⁻¹ * ∑ c ∈ Finset.Icc 1 N, (20 * Cdiv) * (c : ℝ) ^ (-(1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc ↦
            hterm_le c (Finset.mem_Icc.mp hc).1) (by positivity)
      _ = (20 * Cdiv) * (((N : ℝ))⁻¹ * ∑ c ∈ Finset.Icc 1 N, (c : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (20 * Cdiv) *
          (((N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) + (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)))) := by
          gcongr
      _ = (20 * Cdiv) * (((N : ℝ) ^ (-(1 / 2 : ℝ))) + ((N : ℝ) ^ (-(1 / 8 : ℝ)))) := by
          congr 1
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNR.ne', one_mul, Real.sqrt_eq_rpow,
            inv_mul_eq_div]
          nth_rw 2 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_sub hNR]
          congr 2; norm_num

end TauCeti
